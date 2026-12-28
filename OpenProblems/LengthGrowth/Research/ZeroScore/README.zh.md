# 固定尺度上的极限

[原稿第 4 节和式（13）](../LongChords/PhaseThroughZeros.md) · [移动弦测试](../../LengthGrowth/LongChords/ZeroChordTests.lean) · [正则速度](../../LengthGrowth/LongChords/ZeroAction.lean) · [端点与可测性](../../LengthGrowth/LongChords/ZeroScore.lean)

`Cap.test_rule` 从位置的空间变差上界导出平滑梯度差商的变差上界。`Cap.together` 沿收敛的时间序列同时选取两个坐标的子列，在实线几乎处处收敛到右极限代表。平移保持零测集，因此同一结论适用于弦的两个端点。

`Cap.action_pass` 和 `Cap.work_band` 分别在固定弦长、固定正尺度区间验证速度项的时间积分极限。`Cap.score_band` 允许任意时钟端点。`Cap.trace_meas` 先对位置原函数取极限，再取右侧差商，得到进入空间积分的位置代表的联合可测性。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.ZeroScoreAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 419 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/ZeroScoreAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords.Recovery.Material.Zero` 中 1552 个声明，其中 1172 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
