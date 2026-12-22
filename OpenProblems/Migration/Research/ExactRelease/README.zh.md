# 一次收缩同时得到两条精确轨道

[`exact_release`](../../Migration/Carrier/Release/ExactRelease.lean) 从光滑正则的周期相位 $Y$、相位演化律和[非线性单周期分支](../PrescribedExit/README.zh.md) 出发，证明存在 $F,\eta>0$，使所有足够大的周期数 $N$ 和所有 $r^2\le\eta$ 都适用。慢时间区间为 $[A,B]$，其中 $A<B\le0$，物理时间区间为 $[N^2A/\kappa,N^2B/\kappa]$。

## 精确方程与两条曲线的距离

在开时间区间内，背景轨道 $X_0$ 和离开轨道 $X$ 都在空间上闭合、四次连续可微、切向量非零，并逐点满足自由弹性流的法向方程。`Twin` 中的两条跟踪估计共享同一个函数 $U$，它满足 $|U|\le F$ 与 $|\partial_xU|\le F/N$。

设 $H$ 为式（12.3）的实际位移，则 `Twin.positions` 和 `Twin.tangents` 给出

$$
|X-X_0-H|\le 2F/N,\qquad
|\partial_x(X-X_0-H)|\le 2F/N .
$$

第一式包括时间端点。第二式在开时间区间内成立。保留 $U$ 可以直接比较绝对位置。

## 为什么能固定振幅

[`release_inputs`](../../Migration/Carrier/Release/CoupledRelease.lean) 把五个场分量的大小和[误差的额外逆周期因子](../LocalizedDefect/README.zh.md)放进联合范数。`solve_release` 用一个实值收缩同时解出两个修正。控制振幅的阈值由相位和单周期分支决定，与 $N$ 无关。

这一步得到长时间区间上的有限正则性法向解。初始嵌入见下节，后续仍需处理离开后的延拓和相位构造。

## 接续证明

[离开轨道的初始嵌入与长度极限](../EmbeddedRelease/README.zh.md)证明初始时刻的嵌入、长度极限和严格间距余量，并给出整个相位区间内的统一弦长下界。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Release.ExactReleaseAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 742 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Release/ExactReleaseAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Release` 中 371 个声明，其中 279 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
