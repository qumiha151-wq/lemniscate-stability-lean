# 把非线性不动点的验证降到二阶

[ReadFamily.lower_limit](../../LengthGrowth/ActualFlow/ReadLowLimit.lean) 给出下述充分条件。取固定的旋转剖面与固定常数，令初始四分之一弧长 $R$ 充分大。在外力空间的闭球 $\|g\|\le 1/R$ 上，用[连续响应](WeakResponse.md)得到 $u_g$，用[长度方程](ResponseLength.md)得到 $b_g$。

设 $L=R+\omega t$，$m_g=1+b_g/L$，$J_{4,g}=\partial_x^4u_g$。用 $\|\cdot\|_\eta$ 表示在 $0<x<L(t)$、$t>0$ 上先乘 $e^{\eta t}$ 再取时空 $L^2$ 范数。令 $\mathcal S_g$ 为[完整的非线性右端](../../LengthGrowth/ActualFlow/ScaleSource.lean)。它精确分成
$$
 \mathcal S_g=\mathcal L_g-\mathcal P_g,\qquad
 \mathcal P_g=(m_g^{-4}-1)J_{4,g}.
$$
这里 $\mathcal L_g$ 只涉及 $u_g$ 及其一、二阶空间导数，包括这些量的空间积分和已解出的长度。两项等式均按几乎处处理解。

只要能对 $\mathcal L$ 证明以下两式，就有唯一的球内自洽外力，以及相应的弱曲率方程、长度方程和初始闭合
$$
 \|\mathcal L_0\|_\eta\le\frac{1}{4R},\qquad
 \|\mathcal L_g-\mathcal L_j\|_\eta\le\frac14\|g-j\|.
$$
Lean 中的 [sourceBudget](../../LengthGrowth/ActualFlow/ReadBudget.lean) 以可积的时间上界表述这两式。它要求加权空间范数的平方几乎处处小于等于该上界，且上界积分至多是目标常数的平方。**这两项估计在本定理中仍是前提。** 零输入时因有初始闭合校正，$u_0$ 未必为零。

## 为什么四阶项可直接处理

[ReadPrincipal](../../LengthGrowth/ActualFlow/ReadPrincipal.lean) 将线性化算子和远场算子中的 $-v^{(4)}$ 同时提取，参考算子中两份四阶导数相消，只剩公共主项。物理坐标下同一主项多一个 $m_g^{-4}$。此恒等式只需膨胀因子为正。回到弱导数时，[ReadFamily.low_formula](../../LengthGrowth/ActualFlow/ReadRemove.lean) 正好把该项单独剥离。

由 $|b_g|\le1/2$ 以及 $L\ge R$，
$$
 |m_g^{-4}-1|\le32/R,\qquad
 |m_g^{-4}-m_j^{-4}|\le128 |b_g-b_j|/R .
$$
取 $A=4K(1+M+(4+J)N)$，长度灵敏度常数为 $H$，长度阈值为 $r_\eta$。四阶能量差界是 $2A\|g-j\|$，单个输入的界为 $2P_j$，其中 $\sqrt R P_j\le r_\eta$。将主项差写成系数乘导数差与系数差乘导数两部分，第二部分中恰好抵消了从长度差带来的 $\sqrt R$。[ReadHighEstimate](../../LengthGrowth/ActualFlow/ReadHighEstimate.lean) 在整个允许的输入球上证明
$$
 \|\mathcal P_g-\mathcal P_j\|_\eta
 \le\frac{128A+512Hr_\eta}{R}\|g-j\|.
$$
[ReadSmallBall](../../LengthGrowth/ActualFlow/ReadSmallBall.lean) 还给出 $P_0=o(1/R)$，故 $\|\mathcal P_0\|_\eta\le64P_0/R$ 也满足所需界。这里没有对四阶导数使用逐点上界。

## 从估计到弱方程

1. [ReadWhole](../../LengthGrowth/ActualFlow/ReadWhole.lean) 和 [ReadMeasure](../../LengthGrowth/ActualFlow/ReadMeasure.lean) 证明真实右端有联合可测代表。[ReadSliceSource](../../LengthGrowth/ActualFlow/ReadSliceSource.lean) 证明其几乎每个时间切片都平方可积。
2. [ReadLift](../../LengthGrowth/ActualFlow/ReadLift.lean) 对右端乘权重并在移动区间外置零，给出外力空间中唯一的元素及精确范数公式。
3. [ReadCriterion](../../LengthGrowth/ActualFlow/ReadCriterion.lean) 将验证归结为零输入和输入差的两个积分估计。两部分各用四分之一的预算，总的 Lipschitz 常数至多 $1/2$。闭球的完备性给出定点，无需逐时间步验证。

唯一性只涉及指定闭球内的加权零延拓外力。正时间光滑性、闭合守恒的适用条件及真实闭曲线流的重建仍需另证。

[Lean 核验记录](PrincipalReductionVerification.json)
