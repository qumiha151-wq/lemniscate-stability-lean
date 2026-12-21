# 用两次周期差分得到定量谱隙

考虑[平稳波](../StationaryWave/README.zh.md)的雅可比算子 $J$，令 $F$ 为复值 $C^4$ 函数，对实部、虚部分别作用 $J$。若

$$
 JF=zF,\qquad F(s+2\pi)=\mu F(s),\quad |\mu|=1,\quad F\ne 0 ,
$$

则存在与 $F,\mu,z$ 无关的常数 $c>0$，使得

$$
 |z|\ \ge\ c\,|\mu-1|^2.
$$

[`Jet.bloch_gap`](../../Migration/Carrier/SpectralGap.lean) 因此给出所有远离 $1$ 的乘子共用的下界。写成频率 $\mu=e^{2\pi i\xi}$，右端为 $4c\sin^2(\pi\xi)$。若 $\mu=1$ 且 $F$ 与两个平移方向正交，[`Jet.periodic_gap`](../../Migration/Carrier/SpectralGap.lean) 给出另一个严格正的统一下界。这些结论针对经典特征函数。

## 为什么是二次

给定 $f=JF$，把[一阶方程](../JacobiModes/README.zh.md)的四个初值都取零，所得特解记为 $G$。在三个周期上，逐次积分给出[一致估计](../../Migration/Carrier/PrimitiveBounds.lean)

$$
 \max_{0\le s\le 6\pi}|G(s)|
 \le A\int_0^{6\pi}(|\Re f|+|\Im f|)\,ds .
$$

设 $\Delta F(s)=F(s+2\pi)-F(s)$。因为 $F-G$ 是齐次解，[二阶差分](../../Migration/Carrier/SecondDifference.lean)完全消去它，故

$$
 (\mu-1)^2 F=\Delta^2 F=\Delta^2 G .
$$

在第一个周期取 $|F|$ 的最大点，利用 $|F|$ 周期和 $f=zF$，即可约去 $\max |F|$。证明同时得到[非齐次估计](../../Migration/Carrier/BlochEstimate.lean)，不要求 $f$ 是特征函数的倍数。

## 周期情形

平移由[正交投影](../PeriodicInverse/README.zh.md)消去。对任意与平移正交的周期实值场 $v$，Lean 直接证明

$$
 \sup_{\mathbb R}|v|\ \le B\int_0^{2\pi}|Jv|.
$$

见[显式逆的估计](../../Migration/Carrier/OrthogonalBound.lean)与[实轴上的结论](../../Migration/Carrier/UniformInverse.lean)。复值情形对两个分量分别使用该估计。

## 接续证明

[唯一的负特征方向](../GroundMode/README.zh.md)直接从负指数和周期逆构造光滑的单位负特征函数。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.BlochGapAudit`。本组 9 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 39 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/BlochGapAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier` 中 496 个声明，其中 391 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
