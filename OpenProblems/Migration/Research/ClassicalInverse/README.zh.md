# 离开驻波时各阶系数的统一逆

解析稿 `12.1 需要沿驻波唯一的不稳定方向离开。这里改用振幅展开。设 $\mu_0<0$ 是周期 Jacobi 算子 $\mathcal J$ 的负特征值，$\lambda=-\mu_0$。把时间写进振幅 $z=d\,e^{\lambda s}$，则 $\partial_s z^k=k\lambda z^k$。

[`classical_inverse`](../../Migration/Carrier/Departure/ClassicalInverse.lean) 证明对每个 $k\ge 2$ 和每个光滑实周期函数 $f$，方程

$$
(\mathcal J+k\lambda)u=f
$$

有唯一光滑实周期解。Lean 中用 $k=m+2$ 覆盖这些次数。一次项由[负特征函数](../GroundMode/README.zh.md)单独给定。

## 一个估计同时控制全部次数

[`negative_unique`](../../Migration/Carrier/Departure/PowerInverse.lean) 将复特征函数拆成两个实分量，再用负方向的唯一性。对任意周期特征值 $\mu$，有

$$
k\lambda+\mu\ge\lambda,\qquad
|\mu|\le k\lambda+\mu,\qquad
k\lambda\le 2(k\lambda+\mu).
$$

因此无需逐个计算特征值。利用已有的双向基变换，`solve_bound` 对复 Fourier 求解器给出

$$
\|u\|_{j+4}+k\lambda\|u\|_j\le C_j\|f\|_j.
$$

这里范数是带权绝对 Fourier 系数和，$C_j$ 与 $k$ 无关。[`response_eq`](../../Migration/Carrier/Departure/PowerResponse.lean) 把这一求解器的输出还原为实函数的四阶微分方程。

还须证明非线性各项可在同一收敛半径内求和，才能得到实际离开驻波的演化。

## 接续证明

[联合振幅级数的完备空间与线性解](../SeriesResponse/README.zh.md)把逐阶逆放入同一个完备空间，控制位移、导数和它们的差。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Departure.ClassicalInverseAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 676 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Departure/ClassicalInverseAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Departure` 中 91 个声明，其中 74 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
