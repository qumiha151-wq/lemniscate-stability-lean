# 正应力短弧上的长度与法向二次矩

[原稿第 2 节](../LongChords/PhaseThroughZeros.md) · [原坐标下的矩](../../LengthGrowth/LongChords/ZeroCovariance.lean) · [短弧估计](../../LengthGrowth/LongChords/ZeroIntervals.lean)

`Visit.coupled` 同时保留实际流的两分量，`Axis.Aligned.frame` 将法向测试分解到应力及其正交方向。`Joined.covariance` 先对加权二次矩取极限。应力方向与正交方向的系数分别为 2/3、1/3，混合项为零。

`shield_limit` 用连续函数从外侧逼近短弧。`remove_weight` 只在极限权重严格为正的闭区间使用局部下界。`Joined.length_bound` 和 `Joined.tensor_bound` 给出这些区间的积分上界。它们是式 (8) 对偶估计所需的方向，允许零点处另有集中质量。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.ZeroIntervalsAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 382 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/ZeroIntervalsAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords.Recovery.Material.Zero` 中 730 个声明，其中 536 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
