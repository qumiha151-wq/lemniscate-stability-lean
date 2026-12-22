# 常系数四阶方程的精确求解

[`solve_exact`](../../Migration/Carrier/Damped/ConstantInverse.lean) 给出长周期圆柱上的零初值解。取 $d,L>0$，在时间段 $[a,b]$ 上考虑

$$
d^{-1}u_t+L^4u+\partial_x^4u=f,\qquad u(a)=0.
$$

对任意固定阶数 $j$，若 $f$ 的加权傅里叶范数不超过 $M$，则

$$
\|\partial_x^i u\|_j\le L^{i-4}M,\qquad 0\le i\le4.
$$

这些常数与参数周期和时间段长度无关。四阶项的系数正好是 1。$L\ge 1$ 时，所有低阶项至少多出一个 $L^{-1}$。

## 证明中的两个步骤

1. [`spatial_gain`](../../Migration/Carrier/Damped/ModeEstimates.lean) 使用每个频率的指数积分公式和 $L^{4-i}|\xi|^i\le L^4+\xi^4$。`summed_gain` 在求和时保持同一个常数。
2. [`closed_jet` 与 `equation_time`](../../Migration/Carrier/Damped/ClassicalResponse.lean) 把符号运算还原为函数的空间导数和时间导数。解在闭时间段每个时刻都具有四阶连续空间导数，方程在时间内部逐点成立。`solve_sub` 证明解算子保持差值。

这一部分用于修正[与真实末态精确对齐的参考运动](../ComparisonInput/README.zh.md)。沿曲线变化的最高阶系数需另行处理。

## 接续证明

[变系数的统一幂次估计](../PrincipalMultiplier/README.zh.md)利用紧参数族控制幂次，避免对每个频率单独选取截断次数。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Damped.ConstantInverseAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 770 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Damped/ConstantInverseAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Damped` 中 83 个声明，其中 62 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
