# 式（4.12）的逐点傅里叶界

[`pulse_estimates`](../../Migration/Carrier/TimeFourier/PulseSpectrum.lean) 将[快波列各场的时间导数](../FastProfiles/README.zh.md)代入[统一傅里叶定理](../FastSpectrum/README.zh.md)。对所有 $K\ge1$、$0\le\alpha\le1/2$、$n\ge2$、$|\lambda|\le\varepsilon/2$，傅里叶密度在每个角度和每个频率满足
$$
 |\widehat f(\xi,q)|\le C_K|\lambda|\, v(n)\mu(\xi)^\ell E_K(\xi).
$$

| 被延拓的物理量 | $\ell$ | $v(n)$ |
|---|---|---|
| 高度 $y_p$ | 0 | $1/n$ |
| $z_p,b_p,V,D_p-1$ | 0 | $1$ |
| $z_p', I_p$ | 1 | $1$ |
| 高度误差 $E_p$ | 1 | $1/n^2$ |
| 积分质量误差 $P_p$ | 0 | $1/n^2$ |

`Recovers` 要求每个密度连续、可积，并对每个 $t\le0$ 反演为 $e^{-\alpha t}f(t,q)$。`data_continuous` 进一步验证，若各负时间切片和切换时刻的切片都对角度连续，则密度对角度与频率联合连续。

上表的 $1/n^2$ 来自两种不同的机制。积分质量误差在时域已经有这个大小。高度误差在时域只有 $1/n$，改用一阶傅里叶界后再得到一个 $1/n$。

## 接续证明

[连续函数空间中的式（4.12）](../PulseWindow/README.zh.md)给出在连续函数空间中绝对可积的傅里叶密度，并反演到切换时刻。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.TimeFourier.PulseSpectrumAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 73 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/TimeFourier/PulseSpectrumAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.TimeFourier` 中 157 个声明，其中 118 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
