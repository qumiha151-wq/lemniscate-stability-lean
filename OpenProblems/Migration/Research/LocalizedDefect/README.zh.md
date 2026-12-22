# 冻结抵消与额外的逆周期因子

[`gain_bound`](../../Migration/Carrier/Release/LocalizedDefect.lean) 给出非线性求解器需要的估计。背景上加入[实际位移](../ReleaseBounds/README.zh.md)后，多项式形式的方程误差变化在两种时间范数下都满足

$$
\|\Delta\mathcal P\|_{j,\infty},\quad
\|\Delta\mathcal P\|_{j,1}\ \le\ C_j r^2/N .
$$

这里 $r$ 是平方根振幅，$N$ 是周期数。常数适用于所有满足 `Range` 的区间。

## 怎样取得两个因子

1. [`law_rescale` 和 `frozen_test`](../../Migration/Carrier/Release/FrozenCancellation.lean) 证明单周期解乘以复数 $\zeta$ 时，时间要乘 $|\zeta|^{-4}$。冻结慢变量后，背景与加入位移后的误差都为零。
2. [`test_at`](../../Migration/Carrier/Release/TestRegular.lean) 验证多项式测试对任意场增量光滑。中间插值可以经过零切向量。
3. [`double_factor`](../../Migration/Carrier/Release/DoubleDivision.lean) 先沿场增量积分导数，提出 $r^2 z^2$，再沿逆周期 $e$ 积分导数，提出 $e$。冻结只改 $e$，保留慢时间和慢空间坐标。这里 $z=(1-\tau)^{-1}$，两个步骤都允许参数取零。
4. [`tested_bound`](../../Migration/Carrier/Release/LocalizedDefect.lean) 只用测试的光滑性、双周期性和冻结抵消。将余项拉回实际轨道后，由 $z^2$ 的可积性得到时间积分界。

这一步验证式（12.4）第二组估计的多项式版本。原始速度分母的核对见下节。

## 接续证明

[原始几何方程的两组估计](../PhysicalEstimates/README.zh.md)验证原始法向速度，合并式（12.4）的两组估计。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Release.LocalizedDefectAudit`。本组 5 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 734 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Release/LocalizedDefectAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Release` 中 292 个声明，其中 214 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
