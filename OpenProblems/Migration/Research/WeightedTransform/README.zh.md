# 指数时间权与傅里叶乘子

[`Bounds`](../../Migration/Carrier/TimeFourier/WeightedTransform.lean) 记录负半轴上各阶导数的共同估计 $|f^{(j)}(r)|\le C_j A\exp(r/2)$。令 $R_j$ 为[有限反射延拓](../PastExtension/README.zh.md)，$n\ge2$，$0\le\alpha\le1/2$，并设
$$
 Z_j(t)=e^{-\alpha t}(R_j f^{(j)})(n^2t).
$$
`wave_deriv` 在整个实轴上验证 $Z_j'=n^2Z_{j+1}-\alpha Z_j$。`tail_mass` 和 `Bounds.wave_bound` 用 $\exp(-n^2|t|/4)$ 控制每一项，这个上界的积分恰为 $8/n^2$。

## 一次分部积分

使用角频率 $\xi$，`formula` 验证核为 $e^{-it\xi}$。`shifted` 给出的恒等式是
$$
 (i\xi+\alpha)\widehat Z_j(\xi)=n^2\widehat Z_{j+1}(\xi).
$$
`Bounds.step` 和 `Bounds.size` 因而给出
$$
 |\xi|\,|\widehat Z_j|\le n^2|\widehat Z_{j+1}|,\qquad
 |\widehat Z_j|\le 8L_{m,j} C_j A/n^2,
$$
其中 $L_{m,j}$ 是反射的绝对系数界。这样就能对 $\alpha=0$ 和 $\alpha=1/2$ 使用相同的常数，无需逐阶展开乘积导数。

## 接续证明

[任意阶频率衰减和两种傅里叶界](../FastSpectrum/README.zh.md)统一估计全部频率并验证傅里叶反演。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.TimeFourier.WeightedTransformAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 3 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/TimeFourier/WeightedTransformAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.TimeFourier` 中 77 个声明，其中 60 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
