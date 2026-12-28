# 速度的局部控制

[原稿第 2 节末](../LongChords/PhaseThroughZeros.md) · [平方可积性](../../LengthGrowth/LongChords/ZeroSquareVelocity.lean) · [短弧上界](../../LengthGrowth/LongChords/ZeroArc.lean) · [配对误差](../../LengthGrowth/LongChords/ZeroGrid.lean)

`Limit.slice_budget` 从可测时间集上的耗散估计恢复逐时刻的上界。`Limit.r_slices` 和 `Limit.r_square` 分别验证极限速度的空间及时间平方可积性。

`Axis.short` 和 `finite_limit` 从空间维里恒等式推出有限曲线正则速度在短弧上的积分上界，其中保留了 ε 的误差项。`ArcLimit.grid` 将一个周期等分，在每格用平均绝对值加上该格的变差控制测试函数。变差逐格求和后由总预算控制。`vanish_pair` 先固定格长令空间 L¹ 误差趋零，再让格长趋零。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.ZeroGridAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 401 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/ZeroGridAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords.Recovery.Material.Zero` 中 1069 个声明，其中 799 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
