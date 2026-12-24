# 从原角参数的初值推出整圈分离的判据

[`Ready.positive` 和 `Ready.rises`](../../Migration/Carrier/LengthFrame/InitialCriteria.lean)把目标化为初始曲线上的积分和局部比较。满足判据时，从这条曲线开始的每条普通自由流在时刻 `S` 的全部点都有严格正高度。

## 初始数据需要满足什么

取 `δ>0`，满足 `2560000δ≤1` 和 `2560000δS≤1`，其中 `S>0`。对任意 `Im z≤0` 的点，按[局部比较定理](../DiskComparison/README.zh.md)在初始曲线 `γ` 上计算加权弯曲能量 `P` 和局部长度 `J`。

1. 所有这些点都满足 `P≤δ¹⁸`。
2. 只要初始曲线与半径 `2δ⁻⁴` 的闭圆盘相交，就要满足 `δ⁵J≤1`。还要能选择一张前四阶空间导数均不超过 `δ⁶` 的精确参照图像，使圆盘内的初始误差 `r²+rₛ²≤δ⁸²`，且参照末高度超过 `δ³⁷`。

[`Ready.contact`](../../Migration/Carrier/LengthFrame/InitialCriteria.lean)用回避定理排除初始圆盘内没有曲线点的情形。余下的候选点由局部高度估计排除。整个判据不预设正时间曲线的分支数。

## 为什么可直接使用原参数

[`Uniform.tangent_recovery` 和 `Uniform.flow`](../../Migration/Carrier/LengthFrame/IntrinsicMotion.lean)证明从曲率积分重建的切向量就是实际的弧长导数，随后在固定弧长比例下导出局部应力估计要求的运动方程。

[`start_bending`、`start_length` 和 `start_error`](../../Migration/Carrier/LengthFrame/InitialCriteria.lean)使用[弧长坐标](../ArcCoordinates/README.zh.md)，把所有初始条件写成原角参数下的量。对于具体的收缩相位终点，仍需证明第 1、2 项与选择合适的图像。

## 接续证明

[从两个有界原函数估计加权积分](../WeightedIntegrals/README.zh.md)把两个积分上界化为初始曲线上可逐点检查的中段条件或端部条件。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.LengthFrame.InitialCriteriaAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1592 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/LengthFrame/InitialCriteriaAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.LengthFrame` 中 172 个声明，其中 130 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
