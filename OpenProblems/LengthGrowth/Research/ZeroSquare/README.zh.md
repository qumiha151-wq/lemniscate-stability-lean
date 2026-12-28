# 正应力区的带权二次下界

[原稿第 2 节](../LongChords/PhaseThroughZeros.md) · [短弧对偶](../../LengthGrowth/LongChords/ZeroDual.lean) · [配方与积分](../../LengthGrowth/LongChords/ZeroQuadratic.lean) · [实际流](../../LengthGrowth/LongChords/ZeroSquare.lean)

`Axis.Aligned.dual` 先在有限曲线的弧段上配方。`Joined.dual` 传到极限，`Joined.point` 取右侧差商。`optimal` 调用原有的二次型最优测试，所得 `cost` 与 `Dissipation.Gradient.squareCost` 同一，径向和横向系数分别为 3/2 和 3。

`LowerWeight` 允许非负权重随序列变化。对几乎处处的正应力点，任取严格小于极限权重的正数，在足够短的右侧弧段上它最终是有限曲线权重的下界。`Joined.derivative` 证明累计耗散的导数控制带权二次型。积分这条不等式时，累计耗散的奇异部分只会增加总预算。

`Visit.lower_square` 以实际弯曲坐标中的 `fuel` 写出下极限不等式，`Visit.basic` 给出单位权重下的可积性和总量上界。这里处理的是移动时刻的空间估计。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.ZeroSquareAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 387 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/ZeroSquareAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords.Recovery.Material.Zero` 中 802 个声明，其中 588 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
