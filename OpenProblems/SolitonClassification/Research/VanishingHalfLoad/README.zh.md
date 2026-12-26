# 两侧的正则区间和半相位处的力

[分类索引](../NearMinimum/README.zh.md) · [`paired_wings` 和 `Wing.zero_W`](../../SolitonClassification/NearMinimum/VanishingHalfLoad.lean)

这是近极小分类中把弧长估计用于同相位比较的一步。两侧各从同一小截面出发，弧长尺度由各自截面的半径决定。

1. [尺度换算](../../SolitonClassification/NearMinimum/CutStress.lean)给出截面坐标与直径坐标之间的精确关系。两者尺度比趋于 1，因而可统一控制力和驱动项。
2. [正则区间](../../SolitonClassification/NearMinimum/RegularIntervals.lean)给出与序列下标无关的起点。此后相位速度夹在应力幅值平方根的四分之一和两倍之间，直至越过慢时间的峰值。两端的起点可以不同。
3. [半相位处的力](../../SolitonClassification/NearMinimum/VanishingHalfLoad.lean)利用已证明的半相位位置极限，把力的平方范数极限代入峰值处。极限为零，因此沿切线的分量也趋于零。两端同时具备这一估计，并且终点满足位置和切向的匹配关系。

这里没有预设截面之间的零点一一对应。两侧共用的整数标号确定了比较终点。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.NearMinimum.VanishingHalfLoadAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1648 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/NearMinimum/VanishingHalfLoadAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.NearMinimum` 中 2743 个声明，其中 1902 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
