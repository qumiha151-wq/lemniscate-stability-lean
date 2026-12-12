# 物理时间下长度模型的两项渐近式

[EndPath.two_terms](../../LengthGrowth/ActualFlow/EndSecond.lean) 将[长度方程解](LengthElimination.md)的极限转换到物理时间。这里的长度是由四段等长弧和相似尺度**定义**的量。要把结论应用于一条光滑闭曲线流，仍须构造满足曲率方程、边界条件与闭合条件的路径，证明重构后的曲线沿自由弹性流演化。

## 结论

令 $\omega>0$，$\ell(\tau)=R+\omega\tau+b(\tau)$ 为长度方程给出的归一化四分之一长度，
$$
 B=R+\int_0^\infty b'(\tau)\,d\tau,\qquad
 \tau(t)=\tfrac12\log(1+2t),\qquad
 \Lambda(t)=4(1+2t)^{1/4}\ell(\tau(t)).
$$
对满足 [EndPath](../../LengthGrowth/ActualFlow/EndMap.lean) 条件、初始长度足够大且 $\sqrt R\,P\le r_\eta$ 的扰动，有 $|B-R|\le 3/8$，并且
$$
 \frac{\Lambda(t)}{t^{1/4}}
 =2\cdot 2^{1/4}\omega\log t+
 4\cdot 2^{1/4}\left(B+\frac{\omega}{2}\log 2\right)+o(1).
$$
[EndPath.intercept_lip](../../LengthGrowth/ActualFlow/EndSecond.lean) 还证明，在同样的初始长度、权重和速度下，若两条扰动的加权差至多为 $E$，常数项之差至多为 $8\cdot 2^{1/4}D H_\eta\sqrt R\, E$。符号与长度消元定理相同。

对于任意固定时间平移 $s$，[EndPath.leading](../../LengthGrowth/ActualFlow/EndLeading.lean) 给出
$$
 \lim_{t\to\infty}\frac{\Lambda(t+s)}{t^{1/4}\log t}
 =2\cdot 2^{1/4}\omega .
$$
因此对每个固定 $C$，最终都有 $\Lambda(t+s)>C t^{1/4}$。

## 推导

一般的 [length_two_terms](../../LengthGrowth/ActualFlow/EndSecond.lean) 只需 $\ell(\tau)-\omega\tau\to B$。设 $q(t)=(1+2t)^{1/4}/t^{1/4}$。将主项移到左边后，右边精确分为
$$
 4q(t)\left[\ell(\tau)-\omega\tau+
        \omega\left(\tau-\tfrac12\log t\right)\right]
 +2\omega(q(t)-2^{1/4})\log t .
$$
[EndScale](../../LengthGrowth/ActualFlow/EndScale.lean) 给出括号内的两个极限所需的时间换元及尺度极限。两次使用平方根的差商，[EndRoot](../../LengthGrowth/ActualFlow/EndRoot.lean) 得到 $0\le q(t)-2^{1/4}\le1/t$，故最后一项趋于零。时间平移后的首项直接使用已有的 [physical_growth](../../LengthGrowth/ActualFlow/RotatingPhysical.lean)。

[Lean 核验记录](TwoTermLengthVerification.json) · [约化方程](LengthElimination.md) · [原研究稿](LogarithmicClosedFlow.md)
