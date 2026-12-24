# 从简单闭曲线出发的自由弹性流可整体越线任意远

[主定理 `embedded_gap`](../../Migration/Carrier/WeightedOval/EmbeddedMigration.lean) · [两个初始积分界](../InitialOutline/README.zh.md) · [解析稿与分步证明](../Simple/README.zh.md) · [复核记录](verification.json)

给定任意 `L>0` 和任意实数 `R`，存在正时间 `T` 和平面上光滑的闭曲线自由弹性流 `γ`，满足以下条件。

* 初始曲线长 `L`，无自交，且完全位于水平线上方。
* 时刻 `T` 的曲线完全位于水平线下方。
* 初始曲线的最低点与最终曲线的最高点之间的竖直间隔大于 `R`。

取 `R=BL` 即得任意大的相对间隔。每次都可以重新选取初始形状。嵌入性只要求在初始时刻成立。证明过程中使用重参数化。最终的 [`Gap.NormalLaw`](../../Migration/Carrier/NormalMotion.lean) 要求在开时间区间内速度向量等于法向速度乘以单位法向量，切向速度为零。

## 证明的关键一步

[接续定理](../ActualReference/README.zh.md)给出一段收缩的嵌入历史和一段从同一曲线出发的普通自由流。要把微观位移转化为宏观间隔，需要后者在某个正时刻整圈越过经过收缩中心的水平线。

设频率为 `n`，将长度放大 `n` 倍。对任意固定的 `0<κ≤1/10000`，取振幅 `λ=n^(−κ)`、`δ=λ^(1/12)`。证明如下。

1. [实际初始曲线的几何估计](../InitialOutline/README.zh.md)控制分隔线及其下方所有观察点处的两个加权积分。能碰到初始曲线的观察圆盘避开两端转向点。
2. [`chord` 和 `Outline.fits`](../../Migration/Carrier/WeightedOval/DiskMatching.lean)以一次中值定理同时控制角度差和相位的二阶误差。横坐标相同时，两条弧的主高度和主斜率一致。每个圆盘可以共用一个冻结包络和相位尺度的精确周期图解。
3. [`Budget.shallow` 和 `Budget.balance`](../../Migration/Carrier/WeightedOval/EmbeddedMigration.lean)控制图解的前四阶空间导数，并在 `10κ log n` 时将三阶漂移与精确增益的主项抵消。两项合计的下界为 `−3δ³⁷`，而竖直平移超过 `5δ³⁷`。五阶误差和未衰减的波形已计入该界。
4. [加权比较](../DiskComparison/README.zh.md)和[弧长坐标上的分离判据](../InitialCriteria/README.zh.md)把局部下界传给实际曲线，由此得到 [`ordinary_at_horizon`](../../Migration/Carrier/WeightedOval/EmbeddedMigration.lean)。证明直接在浸入曲线上计算，允许圆盘内出现多条弧。

[`switches` 和 `exists_switch`](../../Migration/Carrier/WeightedOval/EmbeddedMigration.lean)在原尺度上得到切换时间 `10κ log n / n⁴`，再用已证明的切换定理和缩放得到 `embedded_gap`。整条链不需要零转数例子的分段数值轨道。

## 接续证明

[指定转数的自由迁移](../FreeMigration/README.zh.md)证明所有非零转数的结论，并给出初始嵌入区间。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.WeightedOval.EmbeddedMigrationAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1599 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/WeightedOval/EmbeddedMigrationAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.WeightedOval` 中 396 个声明，其中 314 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
