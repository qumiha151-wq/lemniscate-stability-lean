# 四阶方程中只需两阶导数的非线性估计

[quad_square](../../LengthGrowth/ActualFlow/QuadSquare.lean) 适用于任意有界二阶背景曲率。[front_quad 和 front_quad_zero](../../LengthGrowth/ActualFlow/QuadFront.lean) 则给出了旋转前沿上的统一估计。采用[仿射方程](AffineEquation.md)中的记号
$$
 N_K(u)=\mathcal B(K+u)-\mathcal B(K)-D\mathcal B(K)u.
$$
右侧相减后用 [bNonlin](../../LengthGrowth/ActualFlow/ScaleAlgebra.lean) 的显式表达式定义 $N_K$，只需 $C^2$ 正则性。与原算子相减所得表达式的恒等性已在 $C^4$ 且 $u(0)=0$ 的情形证明。

在 $[0,L]$ 上设 $K,K',K''$ 的绝对值分别不超过 $D$。设 $u,u',w,w'$ 的绝对值分别不超过 $\delta\le1$，$u-w$ 及其一阶导数的绝对值各不超过 $\varepsilon$。三条函数均为实值 $C^2$ 函数。则存在只依赖于 $D$ 的常数 $C$，满足
$$
 \|N_K(u)-N_K(w)\|_2^2
 \le C\left[L(1+L)^2\delta^2\varepsilon^2+
  \delta^2\|u''-w''\|_2^2+\varepsilon^2\|w''\|_2^2\right].
$$
特别地，对实际前沿 $K=U$，可取 $w=0$、$\varepsilon=\delta$，得到
$$
 \|N_U(u)\|_2^2 \le C\delta^2
 \left[L(1+L)^2\delta^2 + \|u''\|_2^2\right].
$$

## 证明中两处简化

* [局部项](../../LengthGrowth/ActualFlow/QuadLocal.lean)只含一次二阶导数。取差后，将 $u''-w''$ 和 $w''$ 单独提出。余下七个系数是紧集上的连续函数，统一有界。无需单独求出每个多项式的最大值。
* [积分项](../../LengthGrowth/ActualFlow/QuadDrift.lean)的被积函数正是[长度方程余项](../../LengthGrowth/ActualFlow/ScaleEndBound.lean)在伸缩等于一时的特例。重复使用差值估计，再将[两个乘积](../../LengthGrowth/ActualFlow/QuadProducts.lean)按因子取差，得到 $C(1+s)\delta\varepsilon$ 的上界。

[点态估计](../../LengthGrowth/ActualFlow/QuadPoint.lean)合并后平方积分。此处二阶导数的大小只在平方积分中出现。尚需把这一估计用于不同伸缩下的弱解，并完成整个曲率方程的收缩证明。

[Lean 核验记录](QuadraticRemainderVerification.json) · [端点速度](EndpointEstimates.md) · [第一次修正](FirstCorrection.md)
