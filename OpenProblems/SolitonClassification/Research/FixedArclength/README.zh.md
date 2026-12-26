# 固定弧长区间上的两条曲线

[分类索引](../NearMinimum/README.zh.md) · [初值与尺度](../../SolitonClassification/NearMinimum/FixedArclength.lean)

径向段给出的两个截面初值具有共同极限。把差除以比较尺度后，初值之差趋于零。本步证明这两个性质在任意固定的非负弧长区间上足以控制相位与切向转角。

1. [轨迹比较](../../SolitonClassification/NearMinimum/CompactJetControl.lean)将两项驱动系数也放进常微分方程的状态。在极限轨迹的紧邻域上取统一的 Lipschitz 常数，再使用已有的轨迹距离估计。归一化差在移动取值点上仍趋于零。
2. [相位与转角](../../SolitonClassification/NearMinimum/CompactPhaseChange.lean)在振子轨道上用两个坐标恢复初始相位。椭圆恒等式保证至少一个坐标的导数非零，避免在波峰除以零。对相位速度和曲率积分后得到同弧长处相位与转角的归一化差极限。
3. [固定起点](../../SolitonClassification/NearMinimum/FixedArclength.lean)把径向响应给出的极限用于实际出发数据，证明前一步所需的 `Ready` 条件。

这里的比较尺度可以随序列变化。证明没有要求它趋于零。由同弧长比较转为同相位比较还需要控制逆函数的取值点。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.NearMinimum.FixedArclengthAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1654 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/NearMinimum/FixedArclengthAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.NearMinimum` 中 2873 个声明，其中 1999 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
