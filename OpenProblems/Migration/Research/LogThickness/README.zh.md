# 厚度对数的逐点界与积分界

[`logarithmic_bounds`](../../Migration/Carrier/SlowHeat/LogThickness.lean) 对 $e>0$、$D_*\ge0$、$1\le j\le J$ 的[整线延拓](../ExtendedThickness/README.zh.md)证明
$$
 \|\partial_t^j\log\widetilde d\|_\infty\le C_{J,j} M^j,\qquad
 \|\partial_t^j\log\widetilde d\|_{L^1}\le 2 C_{J,j} M^{j-1}
 \log\frac{e+D_*}{d_\infty},\qquad M=4m^2 .
$$
常数与频带大小和厚度无关，时间积分在整个实轴上计算。

## 只需一次积分

取 $V(t)=d'(-|t|)/d(-|t|)$，其中 $d$ 表示负半轴上的原始厚度。`Band.total_variation` 由单调性与两端的精确值验证
$$
 \int_{\mathbb R}V(t)\,dt=2\log((e+D_*)/d_\infty).
$$
这里取等的是反射得到的控制函数的积分。延拓本身的对数导数用上界控制。

`differentiated_balance` 反复微分 $f'=(\log f)'f$，每次保留最高阶对数导数，其余项只含较低阶数。`log_bound` 对任意满足相对导数界的正函数实现这一步归纳。代入厚度后，`logarithmic_pointwise` 给出共同上界 $C_{J,j} M^{j-1}V(t)$，即可同时得到两条估计。

## 接续证明

[厚度对数与共同极限的积分偏差](../LogDeviation/README.zh.md)按每个频率自己的热率积分，证明对数偏差可积。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.SlowHeat.LogThicknessAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 11 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/SlowHeat/LogThicknessAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.SlowHeat` 中 219 个声明，其中 172 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
