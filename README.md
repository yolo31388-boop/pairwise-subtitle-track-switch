# pairwise-subtitle-track-switch

## 领域

应用开发

## 主题

字幕轨道切换与时间轴对齐

## 说明

替换按时间轴对齐、延迟按轨道独立保存、跳转按条目重定位。

## 目录

- `web/__init__.py`
- `web/subtitle.py`：15 个待实现函数，当前全部抛出 `NotImplementedError`
- `tests/test_subtitle.py`：15 个参数化用例
- `conftest.py`：把仓库根目录加入 `sys.path`

## 运行

```bash
python -m pytest -q
```

初始状态：15 个用例全部失败。
