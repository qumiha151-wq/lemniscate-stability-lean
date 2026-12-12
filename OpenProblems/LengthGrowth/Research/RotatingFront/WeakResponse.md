# 从积分代表认出曲率方程

在[长度已消去的输入球](ResponseLength.md)上，对每个外力 $g$ 写 $u=u_g$ 和 $b=b_g$。这里 $L=R+\omega t$。下面只在 $t>0,\ 0<x<L(t)$ 上讨论微分方程，初始值及空间边界另由迹给出。

## 从同一组原函数得到四阶导数

对四阶空间分量再用一次[从两端积分](ContinuousReading.md)的办法，得到连续空间代表 $J_2,J_3$。前一次得到 $J_0=u,J_1=u_x$。再用半轴上的原函数取导数，得到联合可测的四阶分量 $J_4$ 和时间分量 $q$。[ReadProduct](../../LengthGrowth/ActualFlow/ReadProduct.lean) 解决了从平方可积函数类取值时联合可测性的问题。

[ReadSlice 和 ReadSolution](../../LengthGrowth/ActualFlow/ReadWeak.lean) 给出以下性质。对几乎每个时刻，前三个求导等式在区间内部逐点成立，$J_3$ 绝对连续，且其导数几乎处处等于 $J_4$。四个边界迹为
$$
 J_0(0)=J_2(0)=J_1(L)=J_3(L)=0 .
$$
[ReadIdentify](../../LengthGrowth/ActualFlow/ReadIdentify.lean) 用导数的局部性证明 $J_i=\partial_x^iu$ 对 $0\le i\le4$ 同时几乎处处成立。非局部积分项只用 $0<y<x$ 上的函数值，因此移动区间外的延拓不影响结论。这里没有假定切片为 $C^4$。

[ReadSlope](../../LengthGrowth/ActualFlow/ReadSlope.lean) 给出每个非负时间的斜率逐点界。记 $A=4K(1+M+(1+|C|)N)$，$P=A(\|g\|+|Q(K_R)|/\sqrt R)$，则 $|u_x(t,x)|\le Pe^{-\eta t}$。[ReadEnergy](../../LengthGrowth/ActualFlow/ReadEnergy.lean) 对每一阶还有
$$
 \int_0^\infty e^{2\eta t}\|J_i(t)\|_{L^2(0,L(t))}^2\,dt\le (2P)^2.
$$
两种估计都允许取两条路径的差，将 $P$ 换成 $A\|g-j\|$。

## 时间导数与精确的右端

把紧支撑测试函数乘以 $e^{-\eta t}$，其导数中出现的项恰好消去加权方程中的零阶时间项。对两个校正函数分别积分分部，[ReadTime](../../LengthGrowth/ActualFlow/ReadTime.lean) 得到
$$
 \int_0^\infty\int_0^{L(t)}(u\phi_t+q\phi)\,dx\,dt=0 .
$$
于是 $q$ 是 $u$ 的弱时间导数。令 $\mathcal A_L$ 为参考线性算子。[ReadFamily.weak_iff](../../LengthGrowth/ActualFlow/ReadSource.lean) 证明，对任意指定右端 $f$，
$$
 q-\mathcal A_L u=f
 \quad\Longleftrightarrow\quad
 \operatorname{Re}g=e^{\eta t} f
$$
在移动区域内几乎处处成立。取第一次修正所用的实际外力 $g_R$，便得到右端为 $\mathcal S(L,0,0)$ 的弱方程，且初始曲率准确闭合。

完整非线性问题需要 $\mathcal S(L,b_g,u_g)$，其中 $\mathcal S$ 见 [scaleSource](../../LengthGrowth/ActualFlow/ScaleSource.lean)。这里证明了对给定输入的等价性，尚未证明存在与这一右端相符的输入。正时间光滑性和随时间变化的闭曲线重建也仍需证明。

[Lean 核验记录](WeakResponseVerification.json)
