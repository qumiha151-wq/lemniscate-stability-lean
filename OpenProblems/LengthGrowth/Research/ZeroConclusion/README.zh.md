# 零应力处的相位定理

[原稿](../LongChords/PhaseThroughZeros.md) · [去掉截断](../../LengthGrowth/LongChords/ZeroUncapped.lean) · [总定理](../../LengthGrowth/LongChords/ZeroConclusion.lean)

`phase_through_zeros` 在闭时间段光滑、式（1）及正则化损失界（2）下选取一条共同子列。`ThroughZeros.limit` 记录物理时钟与能量的一致收敛、位置在 $C([0,1];L^1)$ 中的收敛和空间 BV 界。若已有这组极限且满足较弱的式（9），可直接用 `Limit.through_zeros`。

`Cap.phase_all_times` 令截断参数趋于零，得到原相位在整个时钟区间上不增。`ThroughZeros.moving` 给出沿损失一致有界的移动时间序列的相位收敛。`ThroughZeros.inverse` 在几乎处处的活动时刻给出逆应力表示。`ThroughZeros.quantitative` 对每个正截断参数给出式（19）。`ThroughZeros.strict` 的严格性适用于物理时间有正增量的截断相位。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.ZeroConclusionAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 448 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/ZeroConclusionAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords.Recovery.Material.Zero` 中 2059 个声明，其中 1603 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
