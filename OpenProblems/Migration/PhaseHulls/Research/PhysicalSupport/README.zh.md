# 物理时间下相位曲线的支撑函数

[共同圆盘第 4 节](../../../Research/PhaseHulls/StrictPhaseHulls.md) · [导数估计](../../PhaseHullFlow/ProjectionBounds.lean) · [投影方程](../../PhaseHullFlow/PhaseDirection.lean) · [物理相位](../../PhaseHullFlow/PhysicalSupport.lean)

`MigrationGeometry.PhaseHulls.regular_strict` 从 [PhysicalPhase](../../../../LengthGrowth/LengthGrowth/LongChords/InteriorEnergy.lean) 出发，对任意固定单位向量 $(A,B)$，证明

$$
t\longmapsto\max_{0\le a\le P}\left(A Y_1(t,a)+B Y_2(t,a)\right)
$$

在内部正则时刻的满测集上严格递增。这里 $Y_1,Y_2$ 用物理时间表示。`peak` 是闭周期上像的上确界，`peak_max` 证明在连续切片上可以取到它。

- `axis_parallel` 用闭合条件和中间值定理，证明每个单位方向上都有与它平行的切向量。因此任何方向的投影都非常值。
- `stress_test` 用长度恒等式已有的两项导数估计控制 $W=r^{-2}$ 的空间导数。关键是单位方向与自身导数正交。
- `projected_equation` 把相位方程投影到该方向。`projection_law` 验证[严格比较](../StrictComparison/README.zh.md)的全部假设。速度的平方积分界直接来自正则物理时间切片。

这个入口只断言正则时刻的支撑比较。端点、停钟区间和原曲线上的统一估计需要另外的极限论证。

## 复核

在 [PhaseHulls](../../lakefile.lean) 运行 `lake build PhaseHullFlow.PhysicalSupportAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 378 个模块，未变动的依赖按哈希复用。[公理检查](../../PhaseHullFlow/PhysicalSupportAudit.lean)覆盖本次导入的 `MigrationGeometry.PhaseHulls` 中 205 个声明，其中 161 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
