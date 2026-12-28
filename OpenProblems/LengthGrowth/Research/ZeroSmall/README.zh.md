# 小应力条件 (2) 推出 (9)

[原稿第 2 节](../LongChords/PhaseThroughZeros.md) · [物理变量](../../LengthGrowth/LongChords/ZeroPhysical.lean) · [耗散预算](../../LengthGrowth/LongChords/ZeroBounds.lean) · [撤去正则化](../../LengthGrowth/LongChords/ZeroSmall.lean)

`physical_loss_eq` 将每个时刻的加权耗散写回原曲线的速度、应力和力。`Cohort.stress_charge` 处理空间换元，`clock_loss_eq` 处理时间换元。`Limit.budget` 在单位权重下给出耗散总上界。

`SmallLoss` 采用原稿式 (2) 的单调正则化解释，即所有正参数 δ 下，权重 1/√(S+δ) 的物理积分有共同上界。`Limit.damped_bound` 将这些积分的控制传至活动时刻。`Visit.limit_cost` 用 Fatou 引理取空间极限，`small_estimate` 用二次型控制 √S 乘应力导数的模平方。

`Limit.small_stress` 证明式 (9)，包括几乎处处的空间可积性及乘上时钟速度后的时间可积性。式 (2) 仍是额外假设。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.ZeroSmallAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 393 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/ZeroSmallAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords.Recovery.Material.Zero` 中 933 个声明，其中 687 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
