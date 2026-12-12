# 先解出长度，再求曲率

[eliminate_length](../../LengthGrowth/ActualFlow/EndMain.lean) 在整个时间半轴上把长度修正唯一确定为给定曲率扰动的函数。它依赖扰动的时间历程。由此可把两个未知量的方程约化为一条带有积分项的曲率方程。[EndPath.reduced_iff](../../LengthGrowth/ActualFlow/EndReduced.lean) 给出经典正则性下的双向推导。曲率方程本身的长期可解性仍需证明。

## 给定扰动时的长度定理

设 $U$ 满足前沿假设，速度 $\omega>0$，归一化时间 $t\ge0$，参考四分之一长度 $L(t)=R+\omega t$。固定任意 $\eta>0$。对充分大的 $R$，下列结论使用与 $R$ 无关的正常数 $D,T$。记
$$
 H_\eta=\frac{6}{\eta}+\frac{4\omega}{\eta^2},\qquad
 r_\eta=\min\{1,(8D H_\eta)^{-1}\}.
$$
给定联合可测的 $u(t,x),v(t,x)$。对几乎所有时间，$u$ 在 $[0,L(t)]$ 上连续，绝对值不超过一，右端斜率为零，几乎处处有导数 $v$。假设 $v$ 平方可积且
$$
 \|u(t)\|_2+\|v(t)\|_2 \le P e^{-\eta t},
 \qquad P\ge0,\qquad \sqrt R\,P\le r_\eta .
$$
这里所有空间范数都取在当时的区间上。[EndPath](../../LengthGrowth/ActualFlow/EndMap.lean) 未对扰动施加时间可微条件。

令 $b$ 为长度偏差，$\ell=L+b$，$m=\ell/L$，$k(t,s)=K_\ell(s)+u(t,s/m)$，其中 $K_\ell$ 为截断前沿。则
$$
 b(t)=\int_0^t r(b(\sigma),u(\sigma))\,d\sigma,\qquad
 r(b,u)=-G[k](L+b)-\omega
$$
在 $|b|\le1/2$ 的连续函数中有唯一解。Lean 中把负时间的 $b$ 延拓为零。这个解局部绝对连续，$b(0)=0$，$|b|\le3/8$，且 $\ell'=-G[k](\ell)$ 几乎处处成立。更精确地，
$$
 \int_0^\infty |b'(t)|\,dt
 \le T e^{-R/128}+2DH_\eta \sqrt R\,P,
 \qquad
 \lim_{t\to\infty}(\ell(t)-\omega t)=R+\int_0^\infty b'(t)\,dt.
$$
对两组这样的扰动，若差的相应加权范数至多为 $E$，[EndPath.lipschitz](../../LengthGrowth/ActualFlow/EndSelect.lean) 给出
$$
 \sup_t |b_1(t)-b_2(t)|\le\int_0^\infty |b'_1-b'_2|\,dt
 \le 2DH_\eta\sqrt R\,E.
$$

## 为什么能在整个时间半轴上消去长度

[单个切片的估计](EndpointEstimates.md)说明可用同一函数控制 $|r(0,u)|$ 和 $r$ 对 $b$ 的 Lipschitz 常数，
$$
 M(t)=|r(0,0)|+D e^{-L(t)/128}
     +D(\sqrt{L(t)}+\|v(t)\|_2)(\|u(t)\|_2+\|v(t)\|_2).
$$
[尾部](../../LengthGrowth/ActualFlow/EndTail.lean)的前两项积分仅需 $1/8$ 的预算。[加权估计](../../LengthGrowth/ActualFlow/EndWeight.lean)把最后一项的积分控制在 $DH_\eta\sqrt R\,P\le1/8$。速度的[可测性](../../LengthGrowth/ActualFlow/EndMeas.lean)来自一阶端点积分公式。

[积分算子](../../LengthGrowth/ActualFlow/EndVolterra.lean)把有界连续函数的半径 $1/2$ 闭球映到半径 $3/8$ 的球内，且严格压缩。[稳定性证明](../../LengthGrowth/ActualFlow/EndStability.lean)用速度差的绝对积分控制任意时刻的位移差，随后吸收含有位移差的项。这一步直接得到总变差控制。[EndActual](../../LengthGrowth/ActualFlow/EndActual.lean) 恢复原长度方程和渐近常数。

## 剩下的单一方程

记上述映射为 $b=\mathcal L[u]$。曲率扰动须满足[仿射方程](AffineEquation.md)的四个边界条件和
$$
 u_t-A_{\rm ref}u=\operatorname{scaleSource}(U,L,\mathcal L[u],u).
$$
在正时间 $t$，若端点速度在该时刻连续，扰动空间切片为 $C^4$ 且在该区间逐点联合可微，则这条约化方程连同边界条件，等价于重构后的曲率和长度满足原系统。此结论只对上述可代入长度映射的路径使用。仍须证明曲率方程的非线性映射有满足相应条件的不动点，并从曲率重构整个光滑闭曲线流。

[Lean 核验记录](LengthEliminationVerification.json) · [非线性余项](QuadraticRemainder.md) · [第一次修正](FirstCorrection.md)
