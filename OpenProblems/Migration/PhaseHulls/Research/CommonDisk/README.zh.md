# 共同圆盘定理与显式半径

[定理原稿](../../../Research/PhaseHulls/StrictPhaseHulls.md) · [半径原稿](../../../Research/PhaseHulls/ExplicitPhaseRadius.md) · [振幅传递](../../PhaseHullFlow/ActualModulus.lean) · [有限频率定理](../../PhaseHullFlow/CommonDisk.lean)

## 结论

`MigrationGeometry.PhaseHulls.Radius.common_disk` 证明，对每组 $0<c<C$、$T_0>0$，存在频率阈值 $K_0>0$。只要 $K\ge K_0$，满足原稿式 (1) 的光滑自由弹性流就有一个圆心 $z$，使
$$
 \overline B(z,\rho K)\subset H(t)\quad\text{对所有 } t\in[0,T_0].
$$
$H(t)$ 是时刻 $t$ 的曲线像的闭凸包。圆心可依赖于曲线，对所有时刻相同。`Flow` 提供流方程、时长、频率和两个上界，`Disk.Slab` 提供初端光滑性和两个下界。初端光滑性按闭时间段上有局部光滑延拓解释，延拓在负时间无需满足演化方程。共同圆盘无需初始力的小量假设。

取[原稿中的常数](../RadiusConstants/README.zh.md)，`Radius.commonRadius` 是
$$
 \rho=\frac{1}{12\sqrt C}\min\left(\frac12,\frac{P_-}{8},J^{-1/(2\nu)}\right)>0 .
$$
频率阈值由紧性给出。另见[严格包含定理](../StrictHulls/README.zh.md)，其中较早时刻可接近零时使用初始力条件。

## 如何接回实际曲线

1. `Relative.Track.modulus` 利用[比较角逼近](../AngularApproximation/README.zh.md)，在给定两点之间靠近两端各找一个误差小的点。两个新点的距离不超过原距离。实际方向连续，故可把角度振幅界传到原来的两点，包含距离恰为 $2h$ 的情形。
2. `Radius.near_zero` 从原稿的中间时刻出发，在所有足够早的正则时刻得到长度 $2h$ 上的方向弦长上界 $1$。这足以给出每个方向的宽度下界。
3. `Radius.subsequence_disk` 将宽度估计、极限支撑函数与停钟时段的包含关系合并。`Radius.finite_disk` 和 `Radius.common_disk` 用反证法回到同一组参数下的所有充分大频率。

## 复核

在 [PhaseHulls](../../lakefile.lean) 运行 `lake build PhaseHullFlow.CommonDiskAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 418 个模块，未变动的依赖按哈希复用。[公理检查](../../PhaseHullFlow/CommonDiskAudit.lean)覆盖本次导入的 `MigrationGeometry.PhaseHulls` 中 1304 个声明，其中 951 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
