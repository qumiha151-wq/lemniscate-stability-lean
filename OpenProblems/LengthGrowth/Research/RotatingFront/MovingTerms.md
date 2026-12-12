# 把伸缩算子与输运项一起消去

[read_core](../../LengthGrowth/ActualFlow/ReadCoreMain.lean) 给出同一个固定旋转剖面、任意小的正权重与一族任意长的参考区间。以下结论适用于实际构造的响应族。取 $L=R+\omega t$，$t>0$，$\|g\|\le1/R$，把时间权重乘在外力上。此处的长度为四分之一弧长。

## 已经控制的两项

记 $v=u_g(t)$，$b=b_g(t)$，$m=1+b/L$，$s=mx$。设 $K$ 为半轴剖面，$K_\ell$ 为截断剖面，$V(s)=v(s/m)$，$G_g=G[K_{L+b}+V](L+b)$。定义
$$
 D_g(x)=B'[K]V(s)-\mathcal A_Lv(x),\qquad
 T_g(x)=\left(-G_g/m-\omega\right)(x/L)v'(x).
$$
$\mathcal A_L$ 是在参考区间上用于求逆的算子。第一项包含[先前单独处理的四阶项](PrincipalReduction.md)及算子所有低阶和积分项，第二项来自坐标随时间变化。

[ReadMoving](../../LengthGrowth/ActualFlow/ReadMoving.lean) 对 $Z=D$ 和 $Z=T$ 分别证明，在所有充分大的 $R$ 上，
$$
 \|Z_0\|_\eta\le1/(8R),\qquad
 \|Z_g-Z_j\|_\eta\le\|g-j\|/8 .
$$
范数 $\|\cdot\|_\eta$ 是先乘 $e^{\eta t}$ 再取移动区间时空 $L^2$ 范数。零输入也做了初始位置校正。

证明的关键是[同一个乘积估计](../../LengthGrowth/ActualFlow/ReadAbsorb.lean)。若系数本身一致趋于零，系数差允许损失 $\sqrt R$。这个损失由被乘的函数在整个输入球上满足 $\sqrt R P_g\to0$ 抵消。具体而言，

* 对算子差，[ReadGapSub](../../LengthGrowth/ActualFlow/ReadGapSub.lean) 在相同长度上逐项作差，再改变长度。[ReadGapBudget](../../LengthGrowth/ActualFlow/ReadGapBudget.lean) 汇总空间能量时保留了显式小量 $|b|+e^{-L/128}$。
* 对输运项，[ReadSpeed](../../LengthGrowth/ActualFlow/ReadSpeed.lean) 证明 $b'_g$ 在整个球上一致趋小，差值由 $C\sqrt R\|g-j\|$ 控制。[ReadAdvection](../../LengthGrowth/ActualFlow/ReadAdvection.lean) 把估计转给速度系数，最后用一阶空间导数的加权能量。

## 待控制的表达式

令 $U=K_{L+b}-K+V$，$N_K(U)$ 是 [B 的精确非线性余项](../../LengthGrowth/ActualFlow/ScaleAlgebra.lean)。完整源等于 $D_g+T_g+F_g$，其中
$$
 F_g(x)=B'[K](K_{L+b}-K)(s)+N_K(U)(s)
   +G_g\,\mathrm{rate}(L+b,1,4s)(K(s)-1).
$$
[ReadFamily.rest_limit](../../LengthGrowth/ActualFlow/ReadCore.lean) 证明，只要
$$
 \|F_0\|_\eta\le1/(4R),\qquad
 \|F_g-F_j\|_\eta\le\|g-j\|/4 ,
$$
就有唯一的球内自洽外力，对应的曲率满足弱方程，长度满足端点方程，初始曲线闭合。两个不等式按可积上界表述，仍为本定理的假设。

无论上面两个假设是否成立，球内每个响应都已有初始闭合、长度微分公式及[长度模型的两项渐近式](TwoTermLength.md)。这些结论尚不足以把模型实现为一条光滑闭曲线流。

[Lean 核验记录](MovingTermsVerification.json)
