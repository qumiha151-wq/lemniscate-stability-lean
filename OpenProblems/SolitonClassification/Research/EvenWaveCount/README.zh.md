# 偶数标号与半周期指标

[分类索引](../NearMinimum/README.zh.md) · [零点计数](../../SolitonClassification/NearMinimum/HalfWaveZeros.lean) · [中心标记](../../SolitonClassification/NearMinimum/CentralOrigin.lean) · [`Pure.identify`](../../SolitonClassification/NearMinimum/EvenWaveCount.lean)

在[半周期构造](../HalfCycleScale/README.zh.md)中记射击截面的高度为 $q$。统一选用高度为 $q/8$ 的首次到达截面。沿任何满足分类条件的此类序列，符号对为 $(+,-)$，振荡段的曲率零点数最终恰为 $2n$，其中 $n$ 是射击所用的半周期指标。

- 每个零点的相位以正速度穿越相应的半周期刻度。终端面位于相邻刻度之间，反射轴上曲率不为零。两半各计 $n$ 个，合并时无重复。
- 中心与射击原点的对应只用到原点处切向载荷为零、位置与应力有界。由极限直径上的位置公式，原点移到峰值后的一个周期中时只能落在径向中心区，中心标记的唯一性给出对应。
- 首次到达截面不会晚于射击截面。若两者之间有零点，径向能量不等式会迫使更早的坐标小于 $q/8$，与首次到达矛盾。

这里的 $2n$ 只计振荡段。对径向段内部的零点数不作额外断言。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.NearMinimum.EvenWaveCountAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1666 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/NearMinimum/EvenWaveCountAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.NearMinimum` 中 3173 个声明，其中 2237 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
