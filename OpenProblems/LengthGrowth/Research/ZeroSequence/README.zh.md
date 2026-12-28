# 不需要应力正下界的坐标恒等式

[原稿第 1 节](../LongChords/PhaseThroughZeros.md) · [有限标架](../../LengthGrowth/LongChords/ZeroFrame.lean) · [实际曲线](../../LengthGrowth/LongChords/ZeroSequence.lean)

`Zero.Axis.exact_velocity` 在有限尺度给出式 (4) 的位置方程。这里 `q`、`U₀`、`U₁` 使用物理时间，在换钟时同乘 `α`。`Axis.dw` 给出应力的空间导数，`Axis.variation` 控制输运系数的总变差。这些计算只除以正则化后的质量和正的尺度。

`Adequate.bounds` 把弯曲能量下界换成质量倒数的上界。`Cohort.pair` 在闭时钟区间的每个切片同时给出两个坐标，识别实际位置、物理速度、应力、耗散和零均值规范。`Cohort.raw_ct` 给出应力在闭矩形上的连续性。初端光滑性沿用 `SmoothStart`，即初端有局部光滑延拓，方程只用于正时间。这里尚未取极限。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.ZeroSequenceAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 370 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/ZeroSequenceAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords.Recovery.Material.Zero` 中 238 个声明，其中 153 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
