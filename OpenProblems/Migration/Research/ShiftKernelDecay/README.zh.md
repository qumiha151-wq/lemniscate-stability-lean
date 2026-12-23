# 时间变换的两种频移估计

[`actual_decay`、`Decay.estimate` 和 `Run.reconstruct`](../../Migration/Carrier/TimeSynthesis/ShiftKernelDecay.lean) 证明原稿公式（3.2）的标量版本，并接入[实际的热方程厚度曲线](../ThinWindow/README.zh.md)。把对数厚度写为 $g=\log d$，其共同极限记作 $l$。设 $F$ 在参数区间上的前 $J$ 阶导数以及自身都不超过 $H$，令
$$
 K(\zeta)=\int_{\mathbb R}e^{-it\zeta}\{F(g(t))-F(l)\}\,dt .
$$

## 两个界同时成立

记 $V$ 为 $\int |g-l|$ 和 $\int |g'|$ 的共同上界。取 $S=n^{0.47}$，$C$ 为前 $J$ 阶厚度导数估计常数的统一上界。对每个 $0\le j\le J$，
$$
 |K(\zeta)|\le H(1+2V)
 \min\left\{\frac1{1+|\zeta|},
 \frac{(2^{J+1}CS)^j}{(1+|\zeta|)^j}\right\}.
$$
实际的 $V$ 至多按 $1+\log n$ 增长。证明用[时间积分界](../CompositionBounds/README.zh.md)逐阶做傅里叶分部积分。原点处同样有效。

当 $J\ge2$ 时，频移核连续且绝对可积。逆变换后加回 $F(l)$ 就逐点还原 $F(g(t))$，因此无需把常数当作可积密度。

## 接续证明

[两个周期逆的真实时间核](../HeatKernels/README.zh.md)同时处理全数据与低频简化数据，给出统一的频移衰减和逐点还原。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.TimeSynthesis.ShiftKernelDecayAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 25 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/TimeSynthesis/ShiftKernelDecayAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.TimeSynthesis` 中 126 个声明，其中 82 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
