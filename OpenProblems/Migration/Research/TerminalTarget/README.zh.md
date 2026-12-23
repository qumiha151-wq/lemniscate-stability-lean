# 修正估计如何推出式（4.1）和（4.2）

[`eventually_target`](../../Migration/Carrier/Correction/TerminalTarget.lean) 对每个固定 $0<\kappa\le10^{-4}$、$C\ge0$ 和自然数 $p$，给出一个对所有充分大偶数 $n$ 都成立的推论。这里 $A=C(1+\log n)^p$，$R$ 表示切换时的高度修正，$r_*=e\lambda^{1/4}$。假设 $R$ 为二阶连续可微，并且
$$
 |R|,\ |R'|\le Ar_*,\qquad |R''|\le(n+1/e)Ar_* .
$$
那么[实际背景](../PastEmbedding/README.zh.md)加上 $R$ 后满足 `Target`。它包括完整的切换等式、[常数项的上下界](../CubicShift/README.zh.md)、奇热解的大小与端点斜率，以及下述误差结论。

## 两个上确界可以在不同位置取得

快速余项与修正合成 $g_n=Y_1(0,\cdot)/n^2+R$。`fast_errors` 从三个导数阶提取一个共同常数，`combined` 把它加到修正常数上。由[修正半径的余量](../CorrectionRadius/README.zh.md)，对任意两个独立角度 $x,y$ 同时有
$$
 |g_n(x)|+|g_n'(y)|\le e\lambda^{1/8}.
$$
`Target.norms` 分两次取上确界，证明
$$
 \|g_n\|_\infty+\|g_n'\|_\infty\le e\lambda^{1/8},
 \qquad \|g_n''\|_\infty\le\lambda^{1/8}.
$$

同一个频率阈值保证了过去各时刻的几何稳定性。只要周期修正的斜率至多 $Ar_*$，两层的分离量就至少为 $e\sin q$。这些结论仍以修正估计为前提，尚需由非线性方程构造修正。

## 接续证明

[非线性修正的有限差分公式](../Polarization/README.zh.md)直接比较两个状态，推导精确的质量、通量和高度差。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Correction.TerminalTargetAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 113 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Correction/TerminalTargetAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Correction` 中 88 个声明，其中 61 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
