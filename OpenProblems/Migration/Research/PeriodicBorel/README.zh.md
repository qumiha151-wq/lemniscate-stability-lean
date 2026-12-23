# 保持周期的光滑端点插值

[`periodic_borel`](../../Migration/Carrier/Collar/PeriodicBorel.lean) 给定任意一列光滑 $P$ 周期函数 $G_n$，其中 $P>0$。值域可以是任意实 Banach 空间。结论给出关于 $(t,x)$ 联合光滑且保持同一空间周期的 $X$，满足
$$
 \partial_t^k X(0,x)=G_k(x)\qquad(k=0,1,\ldots).
$$
不假设 $G_n$ 的范数随 $n$ 有任何统一增长界。

## 每阶只需处理有限多个条件

[`basis_jet` 和 `atom_formula`](../../Migration/Carrier/Collar/BorelWeights.lean) 取原点附近等于 $t^n/n!$ 的光滑紧支撑函数 $b_n$，用 $r_n^{-n}b_n(r_nt)$ 作为系数。它在原点的第 $n$ 阶导数为一，其余各阶均为零。

乘上 $G_n(x)$ 后，只要时间阶数 $k<n$，第 $k$ 阶时间导数就带有因子 $r_n^{k-n}\le1/r_n$。空间周期性保证每个固定阶的空间导数有界。因此可以选取 $r_n\ge1$，把所有 $k,j<n$ 的混合导数范数同时压到 $2^{-n}$ 以下。

对每个固定的 $(k,j)$，只有有限个首项需要单独估计。`Expansion.dt` 与 `Expansion.dx` 分别证明两个变量可以逐项求导。`Expansion.smooth_value` 把这些结论合成联合光滑性。

在自由流的应用中，$G_k$ 将取为从右侧得到的时间导数。这一插值只用于构造负时间的光滑延拓，不要求流方程对负时间成立。

## 接续证明

[从右侧演化得到双侧光滑延拓](../InitialCollar/README.zh.md)把右侧演化与保持周期的插值拼接。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Collar.PeriodicBorelAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 834 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Collar/PeriodicBorelAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Collar` 中 55 个声明，其中 37 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
