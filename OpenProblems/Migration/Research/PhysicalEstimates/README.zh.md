# 原始几何方程的两组估计

[`physical_estimates`](../../Migration/Carrier/Release/PhysicalEstimates.lean) 合并式（12.4）的两组估计，适用于任意固定的非负整数权阶 $j$。设 $X_b$ 为慢调制背景，$H$ 为[单周期解在长曲线上的位移](../ReleaseBounds/README.zh.md)，$r$ 为平方根振幅。只要 $r^2 C_j\le 1/2$ 且周期和时间区间满足 `Range`，则 $X_b+H$ 在整个闭区间上正则，且对 $p=1,\infty$ 分别有

$$
\max\{\|H\|_{j+4,p},\|\partial_\tau H\|_{j,p}\}\le C_j r^2,
\qquad
\|\mathcal E(X_b+H)-\mathcal E(X_b)\|_{j,p}
\le C_j r^2/N.
$$

取 $j=10$ 即为文稿所用的阶数。把两个范数的最大值换成和只需把第一项的常数加倍。

## 速度分母怎样处理

[`padded_pos` 和 `raw_eq`](../../Migration/Carrier/Release/PhysicalDenominator.lean) 给速度平方加一个非负光滑项。速度趋于零时分母仍严格为正，相对切向偏差不超过 $1/2$ 时附加项严格为零。这允许[通用的两次积分求差](../LocalizedDefect/README.zh.md)经过任意中间场。

`tilt_bound` 在紧参数块上控制相对切向偏差。`physical_value` 在实际曲线上去掉延拓，逐点还原 `Modulation.normalized`，包括两个时间端点。因此最后一项直接估计原始的法向速度误差。

## 接续证明

[一次收缩同时得到两条精确轨道](../ExactRelease/README.zh.md)把五个场分量和两种时间范数接入同一个求解器，保留两个解的共同平移。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Release.PhysicalEstimatesAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 736 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Release/PhysicalEstimatesAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Release` 中 333 个声明，其中 250 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
