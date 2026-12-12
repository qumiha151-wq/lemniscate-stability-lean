# 全半平面只用一个行列式

[主定理](../../LengthGrowth/ActualFlow/RowsLine.lean) `exists_resolvent_lines` 把轮廓的存在、实际线性化算子、有限个例外点和整条竖线上的预解估计合并到一个无外加假设的结论中。它们使用同一个轮廓和同一个算子。

设 $A=A_\infty+K$，其中 $K$ 由[紧扰动定理](CompactPerturbation.md)给出。令 $J:D\to H$ 取零阶分量。在 $\operatorname{Re}z\ge-1/8$ 中，仅有限多个 $z$ 会使 $zJ-A$ 没有有界双侧逆。对任意 $\varepsilon>0$，存在 $0<\eta<\min(\varepsilon,1/8)$，使直线 $\operatorname{Re}z=-\eta$ 上的逆 $S(z)$ 处处存在，在每一点附近解析，并且

$$
 \|S(z)\|_{H\to D}+(1+|z|)\|JS(z)\|_{H\to H}\le 2 C_\eta.
$$

若 $T:D\to H$ 满足 $\|Tv\|\le M(\|v\|+\|v'\|+\|v''\|)$，则

$$
 \sqrt{1+|z|}\,\|TS(z)\|_{H\to H}\le C_\eta M .
$$

## 固定一个有限维空间

[前一步](ExponentialResolvent.md)已经给出 $\|(zJ-A_\infty)^{-1}\|_{H\to D}\le300$。把[紧像用有限个小球覆盖](../../LengthGrowth/ActualFlow/RowsProjection.lean)，投影到球心张成的空间 $V$，得到

$$
 K=UN+E,\qquad N:D\to V,\qquad U:V\to H,\qquad \|E\|\le1/600.
$$

这个分解与 $z$ 无关。令 $L(z)=zJ-A_\infty-E$。由于 $300/600=1/2$，同一个 Neumann 估计保证 $L(z)$ 在整个半平面上都有逆。在开半平面 $\operatorname{Re}z>-1/4$ 内，[这个逆解析](../../LengthGrowth/ActualFlow/RowsAnalytic.lean)。

## 用一个标量函数确定全部例外点

令

$$
 d(z)=\det\nolimits_V(I-NL(z)^{-1}U).
$$

[有限维消元](../../LengthGrowth/ActualFlow/RowsSchur.lean)给出 $zJ-A$ 可逆当且仅当 $d(z)\ne0$。非零时的逆为

$$
 L^{-1}+L^{-1}U(I-NL^{-1}U)^{-1}NL^{-1}.
$$

[行列式的解析性](../../LengthGrowth/ActualFlow/RowsDet.lean)来自固定基下的有限多项式。[高频估计](../../LengthGrowth/ActualFlow/RowsFar.lean)保证它在充分大的 $|z|$ 上非零，所以在所需的较小闭半平面内，所有零点都被限制在一个紧集里。[解析函数的孤立零点定理](../../LengthGrowth/ActualFlow/RowsZeros.lean)推出零点有限。避开其有限多个实部，竖线有界部分的估计由紧性给出，其余部分直接使用高频估计。

这个证明也适用于一般的 $|\omega|\le1/8$ 以及满足紧性和二阶估计的 $K$。不需要预先知道例外点的数量、位置或重数。它允许存在不稳定特征值。

## Scope

[Section 2](LogarithmicClosedFlow.md) now has a verified vertical-line resolvent family for the stationary half-line problem. The argument proves neither spectral stability nor a spectral gap about the imaginary axis. The time-dependent right inverse in (8), estimates on growing intervals and nonlinear reconstruction require further work.

[Verification record](ResolventLinesVerification.json)
