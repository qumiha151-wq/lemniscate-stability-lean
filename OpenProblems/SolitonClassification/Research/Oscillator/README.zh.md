# 椭圆轴比与转角函数

[矩的严格界](../../SolitonClassification/Limits/WeightedSquare.lean) · [唯一零点和两个交点](../../SolitonClassification/Limits/ExactLevels.lean) · [四分之一圈积分](../../SolitonClassification/Limits/QuarterDrift.lean) · [核验记录](verification.json)

[椭圆极限文稿](../HighStress/EllipticLimits.tex)第五至六节给出一个选取轴比的函数。本组把此前[依赖矩条件的代数定理](../../SolitonClassification/AngleSplit.lean)应用到实际四次振子，并从给定的三次漂移多项式算出轴比方程。[三次多项式的推导](../SecondDrift/README.zh.md)也已核验。把实际轨道换为极限椭圆是另一个步骤。

## 一个平方给出严格不等式

采用 $U(0)=\sqrt2,\ U'(0)=0,\ U''=-U^3/2$。令 $u=U^2/2$，角括号表示周期平均，$\gamma=\langle u\rangle$。取零均值周期原函数 $r'=u-\gamma$，记 $h=\langle r^2\rangle$。

由 $G=UU'$ 的导数和周期积分，$M_j=\langle u^j\rangle$ 满足[任意阶递推](../../SolitonClassification/Limits/PowerMeans.lean)

$$
M_0=1,\quad M_1=\gamma,\qquad M_{j+2}=\frac{2j+1}{2j+3}M_j.
$$

把前五个矩代入一个非负函数的平均值，得到

$$
\left\langle u(5-42\gamma u+15u^2)^2\right\rangle
=\gamma\left(\frac{5292}{5}\gamma^2-220\right).
$$

若 $\gamma^2\le275/1323$，则 $\gamma<10/21$。在波峰 $u=1$ 处，被积函数严格为正，故左边严格为正，右边却非正。因此 $275/1323<\gamma^2$。再由方差非负得到 $\gamma^2\le1/3$。这也给出了原稿矩阵行列式的符号。

## 零点、最小值和两个不同的轴比

对于 $0<t<1$，令

$$
z(t)=\frac{(1-t^2)^2}{4t^2},\quad
D_0=\frac{2h+14\gamma^3}{3},\quad
B=3\gamma\left(\frac{23}{36}-\frac74\gamma^2\right),\quad K=\frac{3\pi}{32\gamma}.
$$

Lean 验证了 $0<B<D_0$。因此

$$
F(t)=K(1+z(t))(-D_0+Bz(t))
$$

有唯一零点 $t_*$ 和唯一最小点，且 $F'(t_*)<0$。对每个满足

$$
-\frac{K(D_0+B)^2}{4B}<d<-KD_0
$$

的实数 $d$，方程 $F(t)=d$ **恰有两个解**，两处导数异号。这里 $t_*$ 以唯一零点定义，无须采用数值近似。

## 从三次多项式到角度系数

[两种角度积分](../../SolitonClassification/Limits/AngleIntegrals.lean)由显式原函数求出。给定文稿公式 (7) 的[三次多项式](../../SolitonClassification/Limits/CubicDrift.lean)，乘以 $e^{2i\psi}$ 并代入椭圆坐标，实部在任意半圈上积分为零，虚部在第一象限的积分恰好是半圈的一半。除以 $\omega t$ 后的四分之一圈残差在 $t_*$ 处为零且导数严格为负。[转角归一化](../../SolitonClassification/Limits/AngleCoefficient.lean)给出上式 $F(t)$。这里没有假设任何有限阶真实轨道已闭合。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Limits.EllipseMomentsAudit`。本组 17 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 631 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Limits/EllipseMomentsAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits` 中 3402 个声明，其中 2614 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
