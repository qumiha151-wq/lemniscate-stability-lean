# 时钟下的相位增量

[原稿第 3 节](../LongChords/PhaseThroughZeros.md) · [时间微分](../../LengthGrowth/LongChords/ZeroIncrement.lean) · [尺度带](../../LengthGrowth/LongChords/ZeroBands.lean) · [有限曲线](../../LengthGrowth/LongChords/ZeroSlab.lean)

`Cap.density_time` 对 $m\Phi(U_h)$ 求导，质量变化项的系数为 $\Phi-D\Phi\cdot U_h$。`Cap.Run.increment` 证明每个固定正尺度区间的对数积分在两个时钟端点之差等于相应导数的时间积分。

`Cap.actual_run` 使用光滑曲线和真实的弯曲坐标验证这一链式法则的全部输入。`Cap.loss_eq` 保留含 $\epsilon$ 的精确质量变化。`Cap.Finite` 中的三个连续性结论分别处理尺度边界、平方损失、正则速度。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.ZeroSlabAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 412 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/ZeroSlabAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords.Recovery.Material.Zero` 中 1420 个声明，其中 1065 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
