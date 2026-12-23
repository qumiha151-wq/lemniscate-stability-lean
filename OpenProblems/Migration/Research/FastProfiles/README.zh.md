# 快波列各场的时间导数

[`Fast`](../../Migration/Carrier/Pulse/FastProfiles.lean) 用同一个估计表示式（4.12）之前的时间正则性。对于每个固定 $j\ge 0$，振幅满足 $|\lambda|\le\varepsilon/2$，实频率 $n\ge 2$，所有角度 $q$ 以及 $r\le0$，有
$$
 |\partial_r^j f(\lambda,n,r/n^2,q)|\le C_j |\lambda|\, w(n)\exp(r/2).
$$
在 $r=0$ 使用左导数。允许的振幅区间与阶数无关。

| 物理量 | $w(n)$ | Lean 定理 |
|---|---|---|
| 高度 $y_p$ | $1/n$ | `fast_y` |
| 斜率 $z_p$、密度修正 $V$、应变 $b_p$、度量修正 $D_p-1$ | $1$ | `fast_z`、`fast_V`、`fast_B`、`fast_D` |
| 斜率的角导数 $z_p'$、通量 $I_p$ | $n$ | `fast_zq`、`fast_I` |
| 高度误差 $E_p$ | $1/n$ | `fast_E` |
| 积分质量误差 $P_p$ | $1/n^2$ | `fast_P` |

`Family.fast_sample` 证明一次通用的代入法则。固定角度后，折叠的符号和正弦因子与时间无关，可以从各阶导数中提出。支撑内用[非线性时间正则性](../TimeBootstrap/README.zh.md)，支撑外使用局部恒等式。最后两行直接取自[整圈误差界](../CircleErrors/README.zh.md)。

这些是时域估计。要转成频域估计，还需处理跨过 $t=0$ 的延拓及其傅里叶变换。

## 接续证明

[用有限反射延拓负时间剖面](../PastExtension/README.zh.md)用插值给出可直接求导的整线延拓，保留快波列的指数衰减。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Pulse.FastProfilesAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 69 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Pulse/FastProfilesAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Pulse` 中 199 个声明，其中 145 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
