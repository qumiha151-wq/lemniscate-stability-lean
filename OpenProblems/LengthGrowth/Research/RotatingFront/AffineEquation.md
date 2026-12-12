# 仿射变换下的非线性曲率方程

[affine_iff](../../LengthGrowth/ActualFlow/ScaleMain.lean) 证明，在经典正则性下，原曲率方程、长度方程和四个端点条件与下面的系统等价。[affineAt.restore_original](../../LengthGrowth/ActualFlow/ScaleRestore.lean) 直接从新系统的经典解恢复原系统。这里证明了双向变换，尚未给出新系统的全时间解。

## 只使用一次伸缩

归一化时间记为 $t$，令参考长度 $L'= \omega$，实际四分之一弧长 $\ell=L+b$。在 $L,\ell\ge1$ 和 $|b|\le1/2$ 下，取
$$
 m=1+b/L,\qquad s=mx,\qquad
 K_\ell(s)=1+\zeta_\ell(s)(U(s)-1),\qquad
 k(t,s)=K_\ell(s)+u(t,s/m).
$$
这里 $U$ 是定态旋转剖面。$\zeta_\ell$ 在 $s\le\ell/8$ 时为一，在 $s\ge\ell/5$ 时为零。基底用实际弧长 $s$ 表示。扰动的每个空间导数只需乘相应的 $m^{-j}$。这避免了反复微分空间变系数。[ScaleSpatial](../../LengthGrowth/ActualFlow/ScaleSpatial.lean) 和 [ScaleBoundary](../../LengthGrowth/ActualFlow/ScaleBoundary.lean) 验证了导数和边界的变换。初始 $b=0$ 时完全保留[原先选定的初值](InitialLoop.md)。

令 $G_e=G[k](\ell)$。代入 $\ell'=-G_e$ 后
$$
 b'=-G_e-\omega,\quad \frac{m'}m x=(-G_e/m-\omega)\frac{x}{L},\quad
 u_t=\mathcal B(k)(s)+G_e\,\partial_\ell K_\ell(s)+\frac{m'}m x\,u_x .
$$
特别地，输运速度只乘扰动的导数，基底的长度导数局限于截断带。[ScaleTime](../../LengthGrowth/ActualFlow/ScaleTime.lean) 核验了正负号和固定坐标的时间导数。

## 长度方程只需一阶数据

记 $p=K_\ell'(mx)$，$K=K_\ell(mx)$。两条曲率在末端的导数均为零时
$$
G_e=G[K_\ell](\ell)+\int_0^L
\left[2p u_x-2mK^3u+\frac{u_x^2}{m}
  -m\left(3K^2u^2+2Ku^3+\frac{u^4}2\right)\right] dx .
$$
不需要在末端读取二阶、三阶或四阶导数来计算这个积分。[ScaleEndpoint](../../LengthGrowth/ActualFlow/ScaleEndpoint.lean) 还给出了连续扰动、几乎处处导数平方可积且右端斜率为零时的公式。

## 将最高阶项和非线性分开

令 $A=D\mathcal B(U)$，$e=K_\ell-U$，$w=e+u(\cdot/m)$。由 $\mathcal B(U)=0$ 和 [ScaleAlgebra](../../LengthGrowth/ActualFlow/ScaleAlgebra.lean) 中的精确多项式恒等式，
$$
 \mathcal B(U+w)=Aw+N_U(w).
$$
其中 $N_U$ 只用到 $w,w',w''$。它的非局部部分来自
$$
 G[U+w]-G[U]-DG[U]w
 =-ww'+\int_0^s\left[(w')^2-3U^2w^2-2Uw^3-w^4/2\right]dr .
$$
这里需 $w(0)=0$。设 $A_{\rm ref}$ 为[已有移动区间右逆](MovingInverse.md)所对应的算子。新系统写为
$$
 u_t-A_{\rm ref}u=
 (Ae)(mx)+\left[A(u(\cdot/m))(mx)-A_{\rm ref}u(x)\right]+N_U(w)(mx)
 +G_e\partial_\ell K_\ell(mx)+(-G_e/m-\omega)\frac{x}{L}u_x.
$$
[ScaleSource](../../LengthGrowth/ActualFlow/ScaleSource.lean) 定义了这个右端。[ScaleModel](../../LengthGrowth/ActualFlow/ScaleModel.lean) 证明其中的参考算子与复数值求解器的实部吻合。[ScaleEvolution](../../LengthGrowth/ActualFlow/ScaleEvolution.lean) 验证了未满足方程时两边残差也精确一致。

## 适用范围

等价性定理在给定时刻要求空间切片有四阶连续导数，且在相应区间上逐点联合可微。反向定理把正则性条件放在新变量上。[ScaleJets](../../LengthGrowth/ActualFlow/ScaleJets.lean) 也证明了截断差的零至四阶导数与长度导数一致按 $O(e^{-\ell/64})$ 衰减。后续仍需处理弱解空间的非线性估计、存在性、正时间光滑性和完整的几何重构。

[Lean 核验记录](AffineEquationVerification.json) · [闭合的通量不变量](ClosureFlux.md) · [原研究稿](LogarithmicClosedFlow.md)
