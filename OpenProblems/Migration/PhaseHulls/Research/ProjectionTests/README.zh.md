# 相位曲线的一维投影如何求时间导数

[共同圆盘原稿第 4 节](../../../Research/PhaseHulls/StrictPhaseHulls.md) · [投影检验](../../PhaseHullFlow/ProjectionTests.lean) · [物理时间的相位轨迹](../../../../LengthGrowth/LengthGrowth/LongChords/PhaseRealization.lean)

记投影为 $v$，空间导数为 $p$，速度为 $V$。只有满测集上的切片带有方程。`MigrationGeometry.PhaseHulls.Strip.chain` 证明，若 $F$ 在这些切片上由一阶项 $R\,\Delta v+S\,\Delta p$ 从下方控制，误差不超过常数乘两项增量的平方和，且检验函数满足定理列出的可积性、周期性和平方界，则 $\int F$ 有绝对连续的时间代表，满足

$$
\frac d{dt}\int F=\int (R-\partial_a S)V\qquad\text{几乎处处}.
$$

在比较不等式两侧加上等量的二次项，得到可用于 [Clock.chain](../../../../LengthGrowth/LengthGrowth/LongChords/PhaseTimeTrace.lean) 的下支撑。再减掉二次项本身的时间恒等式。该步骤只用弱时间导数，供投影的比较原理使用。

## 复核

在 [PhaseHulls](../../lakefile.lean) 运行 `lake build PhaseHullFlow.ProjectionTestsAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 369 个模块，未变动的依赖按哈希复用。[公理检查](../../PhaseHullFlow/ProjectionTestsAudit.lean)覆盖本次导入的 `MigrationGeometry.PhaseHulls` 中 46 个声明，其中 35 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
