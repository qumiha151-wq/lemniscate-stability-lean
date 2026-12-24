# 从初始局部误差直接控制末时刻高度

给定普通平面自由弹性流，取末时刻 `S` 的任意一点 `z`，以及满足普通图像方程的参照 `V`。取正数 `δ`，在 `z` 处使用距离权重 `u=(1+δ⁸|γ−z|²)⁻¹ᐟ²`。实际曲线只要求闭浸入，可以有自交、竖直切线，也可以在演化中改变图像分支的数目。

## 主定理

[`Probe.accuracy` 和 `Probe.rise`](../../Migration/Carrier/RelativeGraph/DiskComparison.lean)证明

`|Im z−V(S,Re z)| ≤ δ³⁷`。

因此只要 `V(S,Re z)>δ³⁷`，就有 `Im z>0`。每个观察点可以选不同的参照图像。

[`Probe`](../../Migration/Carrier/RelativeGraph/DiskComparison.lean)列出全部条件。除流和图像本身的方程与正则性外，需要下列界。

- `2560000δ≤1`，`2560000δS≤1`。参照图像前四阶空间导数在非负时间的绝对值不超过 `δ⁶`。
- 初始加权弯曲能量 `P(0)≤δ¹⁸`，初始局部长度 `δ⁵J(0)≤1`。两者的定义见[局部截断](../LocalHeightWeight/README.zh.md)。
- 初始曲线上离 `z` 不超过 `2δ⁻⁴` 的点满足 `r²+rₛ²≤δ⁸²`，其中 `r=Y−V(t,X)`，`s` 为实际曲线弧长。

## 中间时刻的估计从哪里来

[`Budget.scale`、`Budget.coefficients` 和 `Budget.small_price`](../../Migration/Carrier/RelativeGraph/StressBudget.lean)从初始条件推出局部长度、曲率和法向速度代价的界。能量估计中可用的时间系数为 `100000(δ+Z(t))`，其积分不超过 `1/2`。

[`Probe.contact` 和 `Probe.envelope`](../../Migration/Carrier/RelativeGraph/DiskComparison.lean)通过局部回避定理找到一个接近 `z` 的初始点，再由参照图像的速度界和斜率界控制整个观察区域的粗略高度。[`Test.energy_bound`](../../Migration/Carrier/RelativeGraph/DiskComparison.lean)把[边缘误差](../LocalExpense/README.zh.md)吸收入时间估计，得到末时刻能量至多 `2δ⁷⁶`。点值估计给出上面的结论。

## 与整条曲线迁移的关系

当 `λ=δ¹²` 时，三阶位移的尺度为 `δ³⁶`。此处的误差比它多一个 `δ` 因子。要用于[匹配的普通流](../ActualReference/README.zh.md)，还须验证运动参数与这些初始界，选出有足够末时刻高度的参照图像，并处理靠近端部的点。

## 接续证明

[普通自由流的弧长坐标](../ArcCoordinates/README.zh.md)构造随时间光滑的弧长逆映射，证明几何量和法向方程在换元后保持不变。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.RelativeGraph.DiskComparisonAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 53 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/RelativeGraph/DiskComparisonAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.RelativeGraph` 中 569 个声明，其中 385 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
