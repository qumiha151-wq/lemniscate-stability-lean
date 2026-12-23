# 任意阶频率衰减和两种傅里叶界

设 $n\ge2$，$\rho=1+|\xi|/n^2$，$\mu=\sqrt{1+|\xi|}$，$E_K=1/[(1+|\xi|)\rho^K]$。对于[具有统一时间估计的剖面](../WeightedTransform/README.zh.md)，[`Bounds.spectral`](../../Migration/Carrier/TimeFourier/FastSpectrum.lean) 验证同一个傅里叶密度满足
$$
 |\widehat Z_0(\xi)|\le C A E_K(\xi),\qquad
 |\widehat Z_0(\xi)|\le \frac{CA}{n}\mu(\xi) E_K(\xi).
$$
常数只由指定阶数及负半轴上的导数界决定，允许 $0\le\alpha\le1/2$。这里 $A$ 是剖面大小，两式分别给出原稿中的零阶界和一阶界。

## 推导

由频域递推，$\rho|\widehat Z_j|\le|\widehat Z_j|+|\widehat Z_{j+1}|$。`Bounds.decay` 归纳得到 $\rho^{K+1}|\widehat Z_0|\le CA/n^2$。再用 $1+|\xi|\le n^2\rho$ 和 $\mu\le n\rho$ 即得两式。全过程对全部频率使用同一条不等式。

当 $K\ge1$ 时，`envelope_integrable` 验证 $E_K$ 可积，`Bounds.representation` 验证频率密度连续、绝对可积，且以 $d\xi/(2\pi)$ 反演后，在每个 $t\le0$ 恢复 $e^{-\alpha t}f(n^2t)$。

## 接续证明

[式（4.12）的逐点傅里叶界](../PulseSpectrum/README.zh.md)对快波列各场验证式（4.12）的逐点频域估计和负时间恢复公式。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.TimeFourier.FastSpectrumAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 4 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/TimeFourier/FastSpectrumAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.TimeFourier` 中 127 个声明，其中 98 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
