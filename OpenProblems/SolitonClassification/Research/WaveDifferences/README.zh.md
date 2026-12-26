# 同相位的差分方程

[近极小分类索引](../NearMinimum/README.zh.md) · [相位比较](../OscillatorPulse/README.zh.md) · [研究稿第 3 节](../HighStress/NearMinimumClassification.md)

在立方根时间 $t$ 下比较两条波段。记 $A=r/t$、$m=A^3$、$W=-X$，其中 $r$ 是应力模的平方根，$X$ 是沿应力的投影。把驱动参数写为 $aPk^2$ 和 $PBk^3$。用 $h,v$ 表示振子，用 $u=h^2/2$ 表示非负投影。两条轨道使用相同的 $t,k$ 和振子符号。

## 可积误差从哪里来

[精确导数与角度修正](../../SolitonClassification/NearMinimum/CubicDynamics.lean) 给出四条恒等式。对满足 `Arc.Motion` 的轨道，把转角 $L$ 改为 $L_c=L-h^3W/(6t^3m)$。相位速度的倒数与 1 相差 $O(t^{-3})$，横向分量由修正后的 $J$ 表成 $t^{-1}$ 乘以有界量。单位生成元恒等式还把 $a-1$ 写成 $t^{-2}$ 乘以有界量。

令 $\delta f=(f_2-f_1)/d$、$M=\delta m$、$N=\delta W$。[差分方程](../../SolitonClassification/NearMinimum/WaveDifferences.lean) 中的 `Arc.Joint` 证明

$$
\begin{aligned}
tM'+3M&=\tfrac92 v^2 N+t^{-1}\delta E_m,\\
N'&=3k^2tu\left(\frac{P_1 M}{A_1 A_2(A_1^2+A_1A_2+A_2^2)}
-\frac{\delta P}{A_2}\right)+t^{-2}\delta E_W,\\
(\delta J)'&=3k^3t^2u\,\delta(PB)+t^{-2}\delta E_J,\\
(\delta L_c)'&=t^{-2}\delta E_L .
\end{aligned}
$$

第一个式子除以 $t$ 后，四个导数的误差都带 $t^{-2}$。前两行的耦合系数在 $P_1>0$ 时非负。

## 一致性条件

[差分估计](../../SolitonClassification/NearMinimum/WaveSecantBounds.lean) 说明何种运算保持两条轨道及其归一化差分的共同界。`uniform_errors` 在 `Close C d` 假设下给出只依赖 $C$ 的系数界，同时适用于四个误差及端点修正。这里需要各状态量和归一化差分有界，且相关分母与零分离。把这些条件落实到实际曲线及证明全局唯一性还需单独论证。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.NearMinimum.WaveDifferencesAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1633 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/NearMinimum/WaveDifferencesAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.NearMinimum` 中 1959 个声明，其中 1338 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
