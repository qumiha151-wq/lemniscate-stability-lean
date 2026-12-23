# 式（4.9）的全局傅里叶估计

[`Odd.global`](../../Migration/Carrier/HeatFourier/OddFields.lean) 处理任意允许的递减频带。若 $K\ge1$、$J\ge K+1$ 且 $N\ge 2m$，则对任意 $0\le\alpha\le1/2$，下表各场先乘 $e^{-\alpha t}$，所得时间密度的模至多为右栏乘 $C_{J,K} E_K(\xi)$。

| 场 | 系数 |
| --- | --- |
| $u-d_\infty\sin q$ | $4D_*/m$ |
| $Z-d_\infty\cos q$ | $D_*$ |
| $Z'+d_\infty\sin q$ | $2mD_*$ |
| $(Z-d\cos q)/\sin q$ 的连续延拓 | $2mD_*$ |
| $\partial_t Z$ | $4m^2D_*$ |

时间常数按第 3 节的约定单独保留。这里 $d_\infty=e+D_*/L_m$。`Odd.past`、`Odd.slope_t` 将这些表达式与过去的热解及其导数对应，包含 $t=0$。`Odd.origin` 证明整条时间轴上的转弯斜率都等于[已经验证的厚度](../ThinWindow/README.zh.md)。

## 转弯处的连续延拓

[`Odd.quotient_eq`](../../Migration/Carrier/HeatFourier/OddSpectrum.lean) 用恒等式
$$
 \cos((2i+1)q)-\cos q=-2\sin q\sum_{a=1}^{i}\sin(2a q).
$$
右侧去掉 $\sin q$ 后是处处光滑的三角多项式。`Odd.quotient_identity` 证明叠加后的等式在转弯处同样成立。

[绝对叠加定理](../Superposition/README.zh.md)给出紧角域上的函数值反演。本页的全局估计不含远离转弯处的额外抵消。

## 接续证明

[第 3 节的时间卷积估计](../EnvelopeConvolution/README.zh.md)用两种频率大小关系同时处理三个权阶，给出显式对数常数。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.HeatFourier.OddFieldsAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 18 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/HeatFourier/OddFieldsAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.HeatFourier` 中 133 个声明，其中 108 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
