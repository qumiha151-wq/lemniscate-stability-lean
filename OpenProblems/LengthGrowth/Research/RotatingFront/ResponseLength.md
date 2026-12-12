# 从外力直接得到长度

[read_family](../../LengthGrowth/ActualFlow/ReadRadius.lean) 把初始位置校正、移动区间上的弱解和[长度消元](LengthElimination.md)放在同一个定义域里。取一次固定的旋转剖面和任意小的许可正权重 $\eta$。可以选取与 $R$ 无关的常数，使下述结论对所有充分大的初始四分之一弧长 $R$ 成立。

设两个校正函数的界为 $M,N$，响应常数为 $K$，初始观测系数满足 $|C|\le 3+J$。定义
$$
 A=4K(1+M+(4+J)N),\qquad \delta=\min\{\rho,r_\eta/A\}.
$$
这里 $r_\eta$ 是长度方程的小量阈值，$\rho$ 是初始几何约束给出的阈值。外力 $g$ 用加权后的时空 $L^2$ 范数度量。[ReadDomain](../../LengthGrowth/ActualFlow/ReadDomain.lean) 在
$$
 \sqrt R\|g\|\le\delta/2
$$
上工作。另一半预算留给截断剖面的初始位置偏差 $|Q(K_R)|$。两者相加，恰好保证[连续代表](ContinuousReading.md)的大小满足长度方程的条件。这个球包含[第一次修正](FirstCorrection.md)使用的真实截断误差 $g_R$。

## 一个输入决定一个长度

对每个这样的 $g$，得到 $u_g$ 及唯一满足小量条件和积分方程的偏移 $b_g$。令 $L=R+\omega t$，$\ell_g=L+b_g$。把端点速度积分分部后，只用到联合连续的 $u_g,\partial_xu_g$。[ReadVelocity](../../LengthGrowth/ActualFlow/ReadVelocity.lean) 说明移动上限下的该积分连续。因此对**每一个** $t>0$，
$$
 \ell_g'(t)=-G[K_{\ell_g}+u_g(t,\cdot\,L/\ell_g)](\ell_g).
$$
这里 $K_\ell$ 是以 $\ell$ 为参数的截断剖面。记 $H=2D(3+\omega/(\eta/2))A/(\eta/2)$，$D$ 是端点估计常数。[ReadFamily.lip](../../LengthGrowth/ActualFlow/ReadMain.lean) 给出
$$
 \max\left\{\sup_t |b_g-b_j|,\int_0^\infty|b'_g-b'_j|\,dt\right\}
 \le H\sqrt R\|g-j\|.
$$
[ReadFamily.seed_size](../../LengthGrowth/ActualFlow/ReadSeed.lean) 进一步给出某个固定的 $A_0>0$，使得当 $\|g_R\|^2\le F e^{-R/64}$ 时，
$$
 \max\left\{\sup_t|b_{g_R}|,\int_0^\infty |b'_{g_R}|\,dt\right\}
 \le \big[A_0+H(\sqrt{RF}+1)\big] e^{-R/128}.
$$
这里代入了第一次修正得到的曲率路径，长度方程自身已精确求解。

## 结论的范围

[ReadFamily.original_iff](../../LengthGrowth/ActualFlow/ReadMain.lean) 说明，在一个给定的正时刻，若该切片为 $C^4$ 且沿整段具有联合可微性，检验原系统只须检验约化曲率方程。这个结论没有假定速度的额外连续性。证明完整的流还需要求出满足非线性曲率方程的外力，并证明相应正则性。

[Lean 核验记录](ResponseLengthVerification.json)
