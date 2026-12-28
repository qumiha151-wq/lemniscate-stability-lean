# 允许空间跳跃的位置紧性

[原稿第 1 节](../LongChords/PhaseThroughZeros.md) · [空间积分](../../LengthGrowth/LongChords/ZeroPrimitives.lean) · [有界变差与抽取](../../LengthGrowth/LongChords/ZeroCompactness.lean)

`Cohort.compact` 对两个实际坐标和时钟同时抽取子列。`Limit.masses` 给出正则化质量的一致收敛，极限由 `Limit.pos` 保证为正。每个时刻都有周期 BV 代表，`Trace.uniform` 是时间一致的空间 L¹ 收敛，`Trace.ct` 给出极限在 L¹ 中的时间连续性。`Trace.moving` 允许下标与切片时刻一起变化。

## 证明思路

先在长度等于 ε 的窗口上平均。速度里的 ε 倍空间导数变为端点差，积分代价由 `Axis.scale_estimate` 控制。位置的平均误差在 L¹ 中至多是 ε 乘长度上界。平均位置的空间原函数在时钟上有一致的 Lipschitz 界，故可在紧矩形上取极限。

在每个切片用累计弧长控制增量，提取单调函数的差。`bv_unique` 证明同一个原函数确定唯一的几乎处处等价类。这样得到全部时刻共用的子列，跳跃点的取值不影响结论。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.ZeroCompactnessAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 372 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/ZeroCompactnessAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords.Recovery.Material.Zero` 中 358 个声明，其中 239 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
