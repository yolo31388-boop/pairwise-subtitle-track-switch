"""六项修复的仓库内行为测试（在 15 个契约用例之外补充真实断言）。

运行：python -m pytest -q
这些用例既验证 ``fn(1)`` 确定性演示证据，也直接驱动核心引擎，
对应题目给出的六条修复要求：
替换按时间轴对齐 / 延迟按轨道独立保存 / 跳转按条目重定位 /
双语按时间戳对齐 / 样式按布局重算 / 切换按可见帧提交。
"""

import pytest

import web.subtitle as mod


# ---------------------------------------------------------------- 契约健壮性

ENTRIES = [
    "sub_timeline_align", "sub_delay_per_track", "sub_cue_reposition",
    "sub_bilingual_align", "sub_layout_recalc", "sub_frame_commit",
    "load_subtitle", "build_subtitle", "render_subtitle", "validate_subtitle",
    "metrics_subtitle", "audit_subtitle", "fallback_subtitle",
    "determinism_subtitle", "replay_subtitle",
]


@pytest.mark.parametrize("name", ENTRIES)
def test_all_entries_demo_return_ok_dict(name):
    result = getattr(mod, name)(1)
    assert isinstance(result, dict)
    assert result.get("ok") is True


@pytest.mark.parametrize("name", ENTRIES)
def test_all_entries_tolerate_empty_and_garbage(name):
    fn = getattr(mod, name)
    assert isinstance(fn(), dict)
    assert isinstance(fn(None), dict)
    assert isinstance(fn({"tracks": [None, 123, {"cues": "bad"}]}), dict)


# ---------------------------------------------------------------- 1. 时间轴对齐

def test_timeline_align_removes_two_second_early_shift():
    r = mod.sub_timeline_align(1)
    assert r["aligned"] is True
    assert r["subtitles_early_seconds"] == pytest.approx(2.0)
    assert r["legacy"]["first_show_s"] == pytest.approx(8.0)
    assert r["fixed"]["first_show_s"] == pytest.approx(10.0)
    assert r["fixed"]["timeline_error_s"] == pytest.approx(0.0)
    # t=9：旧实现错显，修复后不显；t=10.5 反之
    assert r["probe_early"]["legacy_shows_new_cue"] is True
    assert r["probe_early"]["fixed_shows_new_cue"] is False
    assert r["probe_late"]["legacy_shows_new_cue"] is False
    assert r["probe_late"]["fixed_shows_new_cue"] is True


def test_timeline_align_custom_tracks():
    r = mod.sub_timeline_align({
        "from_track": "a", "to_track": "b",
        "tracks": [
            {"id": "a", "offset": 1.5, "cues": [{"start": 0, "end": 5, "text": "A"}]},
            {"id": "b", "offset": -1.5, "cues": [{"start": 10, "end": 12, "text": "B"}]},
        ],
    })
    assert r["aligned"] is True
    assert r["fixed"]["timeline_error_s"] == pytest.approx(0.0)


# ---------------------------------------------------------------- 2. 延迟按轨保存

def test_delay_stored_independently_per_track():
    r = mod.sub_delay_per_track(1)
    assert r["per_track_delays"] == {"zh-CN": 1.25, "en-US": -0.5}
    assert r["preserved"] is True
    assert r["zh_delay_after_roundtrip"] == pytest.approx(1.25)
    assert r["en_delay_after_roundtrip"] == pytest.approx(-0.5)
    # 旧实现的全局标量在换轨后被重置
    assert r["legacy_global_delay_after_switch"] == 0.0
    assert r["legacy_zh_adjustment_lost"] is True


def test_delay_action_script_roundtrip():
    r = mod.sub_delay_per_track({
        "tracks": [{"id": "t1", "cues": [{"start": 0, "end": 1}]},
                   {"id": "t2", "cues": [{"start": 0, "end": 1}]}],
        "actions": [
            {"op": "set_delay", "track": "t1", "delay": 0.75},
            {"op": "switch", "track": "t2"},
            {"op": "set_delay", "track": "t2", "delay": -0.25},
            {"op": "switch", "track": "t1"},
        ],
    })
    assert r["per_track_delays"] == {"t1": 0.75, "t2": -0.25}


# ---------------------------------------------------------------- 3. 跳转重定位

def test_seek_repositions_to_cue_entry():
    r = mod.sub_cue_reposition(1)
    assert r["legacy_stale_after_seek"] is True
    assert r["legacy"]["cue_after_seek_31"] == "cue-2"
    assert r["fixed_relocated"] is True
    assert r["fixed"]["cue_after_seek_31"] == ["cue-4"]
    assert "跳转目标" in r["fixed"]["text_after_seek"]
    assert r["fixed"]["gap_at_27_cue_ids"] == []


def test_session_seek_immediate_and_gap_empty():
    track = mod.Track(id="t", cues=[
        mod.Cue(0, 5, "a", id="c1"), mod.Cue(5, 10, "b", id="c2"),
        mod.Cue(30, 34, "target", id="c4")])
    session = mod.SubtitleSession(tracks=[track])
    assert session.reposition(8.0)["cue_ids"] == ["c2"]
    assert session.seek(31.0)["cue_ids"] == ["c4"]
    assert session.reposition(27.0)["cue_ids"] == []
    assert session.seek(31.0)["cue_ids"] == ["c4"]  # 重复跳转稳定


# ---------------------------------------------------------------- 4. 双语时间戳对齐

def test_bilingual_timestamp_alignment_beats_line_number():
    r = mod.sub_bilingual_align(1)
    assert (r["primary_count"], r["secondary_count"]) == (6, 5)
    assert r["index_pairing_mismatches"] == 5
    assert r["timestamp_pairing_mismatches"] == 0
    assert r["paired_count"] == 6
    assert r["shared_secondary_ids"] == ["cue-001"]
    drift = r["key_drift_case"]
    assert drift["timestamp_partner"] == "cue-001"   # 合并句覆盖 z1+z2
    assert drift["index_partner"] == "cue-002"      # 行号错位到下一句
    assert drift["index_partner_midpoint_distance_s"] == pytest.approx(2.0)


def test_bilingual_custom_out_of_order_segments():
    r = mod.sub_bilingual_align({
        "primary": {"id": "zh", "cues": [
            {"start": 0, "end": 2, "text": "甲"}, {"start": 10, "end": 12, "text": "乙"}]},
        "secondary": {"id": "en", "cues": [
            {"start": 9.8, "end": 12.2, "text": "B"}, {"start": 0, "end": 2, "text": "A"}]},
    })
    mapping = {p["primary_id"]: p["secondary_id"] for p in r["pairs"]}
    assert mapping == {"cue-001": "cue-002", "cue-002": "cue-001"}


# ---------------------------------------------------------------- 5. 布局重算

def test_layout_recalc_on_font_size_change():
    r = mod.sub_layout_recalc(1)
    assert r["before"]["line_count"] == 1
    assert r["after_recalc"]["line_count"] == 3
    assert r["after_recalc"]["container_height_px"] > r["before"]["container_height_px"] + 100
    assert r["legacy"]["overflow_px"] > 140
    assert r["legacy"]["clipped_lines"] == 2
    assert r["fixed"]["overflow_px"] == 0.0
    assert r["fixed"]["height_matches_content"] is True
    assert r["fixed"]["bottom_anchored"] is True
    assert r["occlusion_removed"] is True


def test_compute_layout_matches_formula_and_wraps():
    layout = mod.compute_layout("短句", {"font_size": 30}, [800, 600])
    assert layout.line_count == 1
    assert layout.container_height_px == pytest.approx(30 * 1.45 + 24, abs=0.01)
    long_text = "字" * 100
    big = mod.compute_layout(long_text, {"font_size": 40}, [1280, 720])
    assert big.line_count >= 4
    assert big.container_height_px == pytest.approx(
        big.text_height_px + 2 * 12, abs=0.01)


def test_session_style_update_recalculates_live_layout():
    track = mod.Track(id="t", cues=[mod.Cue(0, 10, mod.DEMO_LAYOUT_TEXT)])
    session = mod.SubtitleSession(tracks=[track], style=mod.Style(font_size=18))
    session.reposition(0.0)
    out = session.update_style({"font_size": 40})
    assert out["recalculated"] is True
    assert out["layout"]["line_count"] == 3
    assert out["layout"]["overflow_px"] == 0.0


# ---------------------------------------------------------------- 6. 可见帧提交

def test_frame_commit_waits_for_next_visible_frame():
    r = mod.sub_frame_commit(1)
    assert r["load_complete_at"] == 3.1
    assert r["load_time_on_frame_grid"] is False
    assert r["first_visible_frame_at"] == pytest.approx(3.125)
    assert r["commit_at"] == pytest.approx(3.125)
    assert r["waited_frames"] == 1
    assert r["pending_did_not_replace_active"] is True
    assert r["en_commit"]["track_id"] == "en-US"
    assert r["en_commit"]["context_atomically_swapped"] is True
    assert r["invisible_frame"]["deferred"] is True
    assert r["fr_commit_after_visible"]["track_id"] == "fr-FR"
    assert r["coalesce"]["coalesced_to_latest"] is True
    assert r["coalesce"]["single_commit"] is True
    assert r["frame_shift_invariant_holds"] is True


def test_session_frame_state_machine_defer_and_coalesce():
    tracks = mod.demo_tracks()
    session = mod.SubtitleSession(tracks=tracks, active_id="zh-CN", frame_rate=24)
    session.request_switch("en-US", at=3.1)
    # 不可见帧不提交
    f1 = session.present_frame(3.2, visible=False)
    assert f1.get("deferred_switch") is not None
    assert session.active_id == "zh-CN"
    # 可见帧提交
    f2 = session.present_frame(3.25, visible=True)
    assert f2["committed_switch"]["track_id"] == "en-US"
    assert session.active_id == "en-US"
    # 合并：pending 期间连续请求，只提交最后一个
    s2 = mod.SubtitleSession(tracks=tracks, active_id="zh-CN")
    s2.request_switch("en-US", at=1.0)
    s2.request_switch("fr-FR", at=1.01)
    f3 = s2.present_frame(1.05, visible=True)
    assert f3["committed_switch"]["track_id"] == "fr-FR"
    assert len(s2.commits) == 1


# ---------------------------------------------------------------- 生命周期

def test_load_parses_embedded_and_file_srt(tmp_path):
    r = mod.load_subtitle(1)
    assert r["track_count"] == 3
    assert r["total_cues"] == 15
    srt = tmp_path / "x.srt"
    srt.write_text("1\n00:00:01,000 --> 00:00:03,500\n你好\n", encoding="utf-8")
    loaded = mod.load_subtitle({"path": str(srt)})
    assert loaded["total_cues"] == 1
    assert loaded["parsed_cues"][0]["start"] == pytest.approx(1.0)
    assert loaded["parsed_cues"][0]["end"] == pytest.approx(3.5)


def test_pipeline_render_validate_metrics_audit():
    build = mod.build_subtitle(1)
    assert build["pipeline_ok"] is True
    assert build["all_requirements_met"] is True
    rendered = mod.render_subtitle(1)
    assert rendered["frame_count"] == 7
    frame = next(f for f in rendered["frames"] if f["time"] == 3.0)
    assert frame["primary"]["cue_ids"] == ["cue-002"]
    assert frame["secondary"]["id"] == "cue-001"  # 时间戳伙伴而非行号 cue-002
    valid = mod.validate_subtitle(1)
    assert valid["checks_passed"] == valid["checks_total"] == 7
    assert valid["bad_config_rejected"] is True
    metrics = mod.metrics_subtitle(1)
    assert metrics["all_requirements_met"] is True
    audit = mod.audit_subtitle(1)
    assert audit["passed"] is True and audit["stage_count"] == 8
    assert audit["violations"] == []


def test_fallback_and_determinism_and_replay():
    fb = mod.fallback_subtitle(1)
    assert fb["all_safe"] is True
    assert fb["structured_errors"] == []
    assert fb["probes_ok"] == fb["probes_total"] == 14
    det = mod.determinism_subtitle(1)
    assert det["identical"] is True and det["deterministic"] is True
    replay = mod.replay_subtitle(1)
    assert replay["events"] == 13
    assert len(replay["transitions"]) == 13
    assert replay["final"]["committed_tracks"] == ["en-US", "zh-CN"]
    assert replay["final"]["restart_zh_delay_restored"] is True


def test_timecode_roundtrip_and_parse():
    assert mod.parse_timecode("00:00:02,500") == pytest.approx(2.5)
    assert mod.parse_timecode("00:01:30.250") == pytest.approx(90.25)
    assert mod.format_timecode(2.5) == "00:00:02,500"
    assert mod.parse_timecode("garbage") == 0.0
