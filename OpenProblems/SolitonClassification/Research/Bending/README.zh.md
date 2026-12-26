# 高应力下的弯曲能量与长度乘积

[能量下界](../../SolitonClassification/Limits/MinimumBending.lean) · [乘积及取等](../../SolitonClassification/Limits/ProductMinimum.lean) · [长度下界](../Period/README.zh.md) · [核验记录](verification.json)

设 $E=\tfrac12\int k^2\,ds$，$L$ 为闭合周期的长度。记 $A^2$ 为最大应力，$\gamma=4\pi/\ell^2$，$D=\sqrt{3\gamma}$，$\omega=D/3$。沿用[椭圆与直径定理](../Limits/README.zh.md)中的归一化。对任意一列 $A\to\infty$ 的闭合自相似浸入曲线，

$$
\liminf\frac{E}{A^3}\ge\frac{4D}{3},\qquad
\liminf\frac{EL}{A^4}\ge 8(1+\gamma).
$$

这两个下界都对全部闭合周期一致成立。还有如下等价关系

$$
\frac{EL}{A^4}\longrightarrow 8(1+\gamma)
\quad\Longleftrightarrow\quad
\frac{L}{A}\longrightarrow 2D(1+1/\gamma).
$$

两种条件都推出 $E/A^3\to 4D/3$，并确定[整个周期内的极限运动](../Period/README.zh.md)。[旋转膨胀解的构造](../RotatingExpanders/README.zh.md)给出了长度达到首项下界的序列，因而两个能量下界也同时取到极限。[最优长度余项](../SharpLength/README.zh.md)与[近最短闭解的分类](../NearMinimum/README.zh.md)还给出纯膨胀和旋转膨胀两族达到长度下界的例子。

## 如何跨过应力零点

用 $t=s/A$ 表示从最大应力点算起的缩放弧长，$Y_n,W_n$ 表示缩放后的位置与应力。若两者在紧区间上一致趋于 $Y,W$，则有

$$
\frac1{A_n^3}\int_0^{A_n t} \frac{k_n^2}{2}\,ds
\longrightarrow \gamma\int_0^t |W(u)|\,du .
$$

[收敛在每个紧区间上一致](../../SolitonClassification/Limits/Accumulated.lean)，也[允许移动端点](../../SolitonClassification/Limits/ArcBending.lean)。证明只需应力的定义给出的恒等式

$$
\frac{k_n^2}{2A_n^2}=Y_n'\cdot W_n,\qquad |Y_n'|=1 .
$$

在某点 $x$ 附近，从累积能量中减去 $Y_n(t)\cdot W(x)$。所得差的导数绝对值不超过 $|W_n(t)-W(x)|$。因此取极限后，这个差在 $x$ 的导数为零。若 $W(x)=0$，能量密度就是零。否则代入已知的极限速度 $Y'(x)=\gamma W(x)/|W(x)|$。两种情形得出同一公式，见[局部证明](../../SolitonClassification/Limits/LocalPrimitive.lean)。

## 一条抛物线同时控制两种极限

最大应力点为 $t=0$。在包含它的非零应力分支上，$Y(0)$ 与相应的振荡方向正交。显式旋转公式和速率界给出

$$
|Y(t)|^2-|Y(0)|^2\le |Y(t)-Y(0)|^2\le\gamma^2 t^2.
$$

利用守恒量 $|Y|^2+3\gamma|W|$，得到对全部 $t$ 成立的[抛物线下界](../../SolitonClassification/Limits/PeakEnvelope.lean)

$$
|W(t)|\ge 1-\omega^2t^2 .
$$

闭合周期的长度足以容纳 $[-1/\omega,1/\omega]$。在该区间积分就得到 $4D/3$。若长度趋于下界，去程应力恰为这条抛物线，回程应力为零，因而[能量也趋于下界](../../SolitonClassification/Limits/MassEquality.lean)。再用乘积中两个因子都有严格正的渐近下界，得到开头的等价关系。

## 复核

在 [SolitonClassification](../../) 目录中用 Lean 4.33.1 运行 `lake build SolitonClassification.Limits.BendingAudit`。本轮 11 个模块均无警告。总依赖图含 250 个模块，已有依赖按源码、编译对象和直接依赖的 SHA-256 复用。[公理检查](../../SolitonClassification/Limits/BendingAudit.lean)涵盖 `ClosedSimilarity.Limits` 的 574 个声明，其中 441 个定理。允许的公理仅为 `propext`、`Classical.choice` 和 `Quot.sound`。
