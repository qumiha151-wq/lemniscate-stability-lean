# 观察时间和端部抬升的尺度

采用原稿第 7 节的时间 `T=10κ log N`。对每个固定的 `0<κ≤1/10000`，令 `δ=N^(−κ/12)`，则振幅为 `δ¹²`，奇频带高度的基本尺度为 `δ⁴²`，且 `exp(−T/2)=δ⁶⁰`。

[`scales_eventually`](../../Migration/Carrier/WeightedOval/InitialScales.lean)证明所有需要的尺度不等式在充分大的频率上同时成立，包括 `2560000δT≤1`。[两个转向点的曲率估计](../TipGeometry/README.zh.md)中取 `U=N^0.19/2`，代入后有

`δ³⁰U³Nd² = N^(1/100−5κ/2)/8`。

右边的指数严格为正，这里也用到了 `κ` 的上界。

## 抬升项

记 `ρ=N^(−39/200)`。抬升项为 `L(q)=N^(−81/100)χ((1−|cos q|)/ρ²)`。[`flat_near`](../../Migration/Carrier/WeightedOval/InitialScales.lean)证明它在 `|sin q|≤ρ` 的每一点附近都是常数。

[`Scales.lift_bounds`](../../Migration/Carrier/WeightedOval/InitialScales.lean)在整个周期内给出 `|L′|≤Cρ²` 和 `|L″|≤2C`。余弦为零时，截断函数已在邻域内消失。其余位置只需在余弦符号固定的邻域里求导。常数 `C` 只取决于固定截断函数的一、二阶导数。

## 接续证明

[实际初值](../InitialOutline/README.zh.md)证明两个积分界，并把局部图比较化为高度和一阶导数估计。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.WeightedOval.InitialScalesAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1595 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/WeightedOval/InitialScalesAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.WeightedOval` 中 196 个声明，其中 149 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
