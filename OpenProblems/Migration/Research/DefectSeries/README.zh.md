# 原始近似曲线在加权傅里叶范数中的误差

[`defect_series`](../../Migration/Carrier/CellFourier/DefectSeries.lean) 对实际近似曲线的归一化法向误差 $E_n$ 给出长周期傅里叶展开。对每个固定的非负整数 $j$，在整个物理时间区间上有

$$
\sum_{q\in\mathbb Z}(1+|q/n|)^j
 \sup_{\tau}|\widehat E_n(q,\tau)|\le C_j n^{-2}.
$$

常数取决于固定的相位轨迹、慢时间区间和阶数。步长 $1/n$ 只需落在已证明的正则范围内。这个估计把[逐点的近似方程](../../Migration/Carrier/LongApproximation.lean)接到了[线性右逆](../PerturbedInverse/README.zh.md)使用的右端空间。

## 一般的双周期系数

[`uniform_series`](../../Migration/Carrier/CellFourier/WindingSeries.lean) 适用于任意满足 `Modulation.Coefficient` 的光滑双周期系数 $F$。它在物理直线上的取值是 $F(e,x,\sigma\tau,x/n)$。估计允许把时间上确界放在每个傅里叶系数内部。

1. [`coeff_decay`](../../Migration/Carrier/CellFourier/CellDecay.lean) 对两个方向分别积分分部。用参数微分处理慢变量，两个频率的权重阶数可以独立选取。
2. [`path_moment`](../../Migration/Carrier/CellFourier/UniformPaths.lean) 在每个方向多取两阶衰减，由两个可和级数的乘积支配双重求和。
3. `recover_double` 用傅里叶唯一性恢复原函数。`recover_fold` 把满足 $q=m+n\ell$ 的系数相加，逐点证明所得单级数在每个时刻给出同一个函数。

在 `defect_series` 中，归一化误差恰好是 $n^{-2}$ 乘以这样的系数。限制到长周期不损失这个因子。

## 接续证明

[移动周期单元的系数方程右逆](../MovingCellInverse/README.zh.md)把实际微分列成 24 个实分量，验证全部低阶条件。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.CellFourier.DefectSeriesAudit`。本组 5 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 572 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/CellFourier/DefectSeriesAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.CellFourier` 中 56 个声明，其中 38 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
