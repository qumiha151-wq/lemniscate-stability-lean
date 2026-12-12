# 定态曲率方程及其线性化

[无条件定理](../../LengthGrowth/ActualFlow/ShortLocalization.lean)给出一个解 $U$，满足[闭曲线构造](LogarithmicClosedFlow.md)第 1 节的四阶定态方程、原点条件和任意阶衰减估计。第 2 节中，线性化和非局部项也可以从这个实际解直接算出。

## 一条适用于任意阶导数的证明

设 $y'=f(y)$，$p$ 为平衡点，且 $|y(s)-p|\le Ce^{-\nu s}$。若 $f$ 和 $g$ 光滑、$g(p)=0$，令

$$
 g_0=g,\qquad g_{n+1}(x)=Dg_n(x)f(x).
$$

每个 $g_n$ 都在 $p$ 处为零。由链式法则，$g(y(s))$ 的第 $n$ 阶导数就是 $g_n(y(s))$。在包含轨道和 $p$ 的闭球上，$g_n$ 有某个 Lipschitz 常数 $L_n$，所以每阶导数都有上界 $L_nCe^{-\nu s}$。这里状态空间为有限维，观察量可取值于任意实赋范空间。这条[通用定理](../../LengthGrowth/ActualFlow/ShortAutonomous.lean)使得我们无需逐次展开高阶微分多项式。

取 $y=(U,U',F,G,\omega)$ 和 $p=(1,0,1/2,-\omega,\omega)$，便得到
$$
 |U-1|+|G+\omega|+\sum_{j=1}^m |\partial_s^j U|\le C_m e^{-s/8}\qquad(s\ge0).
$$

## 非局部项只需一个乘积界

用 $G(0)=0$ 和 $G'=1/2-UF$ 得到积分形式的切向速度。沿 $v(0)=0$ 的光滑方向微分后，将四阶算子与其远端常系数部分作差，只剩 $v''$、$v'$、$v$ 三项及一个积分项。三项系数及其各阶导数满足上面的衰减估计。积分核为

$$
 K(s,r)=-2U'(s)\big(U''(r)+U(r)^3\big)\mathbf1_{\{0<r<s\}}.
$$

这里第二个因子有界。利用 $r<s$，可把第一个因子的衰减平均分给两个变量，

$$
 |K(s,r)|^2\le C e^{-s/8}e^{-r/8}\mathbf1_{\{s>0,r>0\}} .
$$

右边是两个可积函数的乘积。这就证明实际的积分核属于 $L^2(\mathbb R^2)$。这个办法也适用于任意有界的第二个因子。

## What the Lean theorems cover

- [ShortStationary](../../LengthGrowth/ActualFlow/ShortStationary.lean) gives the fourth-order stationary equation, both boundary data at zero and the limit of the end speed. [ShortDecay](../../LengthGrowth/ActualFlow/ShortDecay.lean) proves (5) at all orders.
- [ShortVolterra](../../LengthGrowth/ActualFlow/ShortVolterra.lean) and [ShortLinearized](../../LengthGrowth/ActualFlow/ShortLinearized.lean) differentiate the actual nonlinear formulas along a fixed direction at each spatial point. [ShortTriangular](../../LengthGrowth/ActualFlow/ShortTriangular.lean) proves the product bound in $L^2$. [ShortLocalization](../../LengthGrowth/ActualFlow/ShortLocalization.lean) identifies the action of that kernel in the pointwise linearization.
- [ShortMultiplier](../../LengthGrowth/ActualFlow/ShortMultiplier.lean) treats the scalar symbol $P=z+\xi^4-5\xi^2/2+2$ on $\operatorname{Re}z\ge-1/4$. It shows $|P|\ge(1+|z|+\xi^4)/16$, $|\xi|/|P|\le61/10$ and the weighted bounds through order four.
- [ShortDrift](../../LengthGrowth/ActualFlow/ShortDrift.lean) proves a separate operator result. If $R$ is the two-sided inverse of $A$ and $\|DR\|\le61/10$, correcting the forcing by $(I\pm\omega DR)^{-1}$ gives an inverse $S$ of $A\pm\omega D$ for $|\omega|\le1/8$. Every bounded linear test $T$ satisfies $\|TS\|\le(80/19)\|TR\|$.
- The [project audit](StationaryFrontVerification.json) records the module hashes and axiom check. The inversion theorem is conditional on the base inverse. The construction of the half-line inverse with its Sobolev domain, compactness of the perturbation as an operator, and the moving-interval evolution still require formalization.
