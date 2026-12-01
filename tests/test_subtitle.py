import pytest
import web.subtitle as mod

CASES = [
    ("sub_timeline_align", (1,)),
    ("sub_delay_per_track", (1,)),
    ("sub_cue_reposition", (1,)),
    ("sub_bilingual_align", (1,)),
    ("sub_layout_recalc", (1,)),
    ("sub_frame_commit", (1,)),
    ("load_subtitle", (1,)),
    ("build_subtitle", (1,)),
    ("render_subtitle", (1,)),
    ("validate_subtitle", (1,)),
    ("metrics_subtitle", (1,)),
    ("audit_subtitle", (1,)),
    ("fallback_subtitle", (1,)),
    ("determinism_subtitle", (1,)),
    ("replay_subtitle", (1,)),
]

@pytest.mark.parametrize("fn_name,args", CASES)
def test_contract(fn_name, args):
    fn = getattr(mod, fn_name)
    assert fn(*args) is not None
