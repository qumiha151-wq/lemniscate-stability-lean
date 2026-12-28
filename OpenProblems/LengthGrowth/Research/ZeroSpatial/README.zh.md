# 应力穿过零点的绝对连续性

[原稿第 2 节](../LongChords/PhaseThroughZeros.md) · [累计耗散](../../LengthGrowth/LongChords/ZeroDistributions.lean) · [应力正则性](../../LengthGrowth/LongChords/ZeroSpatial.lean)

任取 `Visit` 中的移动时刻。`extract_distribution` 对非负耗散的原函数作单调选择，`Distribution.disjoint` 保留任意有限组不交短弧的总预算。`local_bound` 在严格正应力的闭弧上以任意小的正系数乘累计耗散增量，余项由可积的极限长度密度控制。

`cross_zero` 取闭弧上的最早和最晚零点。应力分量在这两个点取相同的零值，故只需控制左右两段。单调性和应力的连续性足以传到这两个端点，累计耗散自身可以跳跃。`by_distribution` 再按绝对连续的定义控制不交弧的增量和。`Visit.ac` 将结论应用到实际流的两个应力分量。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.ZeroSpatialAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 384 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/ZeroSpatialAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords.Recovery.Material.Zero` 中 756 个声明，其中 554 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
