# 实际图解的两阶时间导数

[`constructed` 和 `switch_with_jets`](../../Migration/Carrier/ChartRegularity/InitialRegularity.lean) 使用同一条图解，同时给出[切换区间](../InteriorWindow/README.zh.md)和物理场的两阶时间导数。`Seed` 记录原方程、正性、周期性、连续的转点商以及这些有限阶正则性条件。

在 `k=4`、`J=59` 时，`initial_time` 分别处理脉冲、偶频项和扣除第一谐波的奇频项。恢复常驻项后与修正路径相加，`chart_time` 得到高度、斜率、二阶空间导数、应变、转点值、转点商和通量的两阶时间正则性。对每个分量，都存在与过去闭半轴相符的全时间延拓，其时间导数与角度联合连续。

这些结论提供内点正则性论证的有限阶起点。对正时间的延拓不施加物理方程。

## 接续证明

[有限阶图解的质量守恒](../FiniteConservation/README.zh.md)在两阶时间正则性的基础上证明质量守恒及空间积分求导公式。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.ChartRegularity.InitialRegularityAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1123 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/ChartRegularity/InitialRegularityAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.ChartRegularity` 中 159 个声明，其中 118 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
