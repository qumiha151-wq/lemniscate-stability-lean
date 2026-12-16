# 一次自由迁移如何推出任意正长度惩罚下的迁移

令 $E_\lambda=\tfrac12\int k^2\,ds+\lambda L$。取固定的逆时针单位法向 $N=iT$，用有符号曲率。以下证明处理的方程是

$$
X_t=-(k_{ss}+\tfrac12 k^3-\lambda k)N.
$$

**定理。** 设一条光滑零转数闭浸入有一段在等弧长角度坐标中正则的自由解。初值 $\gamma$ 满足 $|\gamma_x|=r>0$，$x\in\mathbb R/(2\pi\mathbb Z)$。初始整条曲线在上半平面，末端整条曲线在下半平面。则存在 $\epsilon>0$，当

$$
c>0,\qquad |\lambda|(cr)^2<\epsilon
$$

时，从 $c\gamma$ 出发的纯法向流也能使整条曲线进入下半平面。观察时刻在解的时间区间内部。对每个固定的 $\lambda>0$，所有充分小的正缩放都适用。

[transfer 的精确假设和结论](../PenalizedMigration/ChargeTransfer.lean) · [物理时间方程](../PenalizedMigration/ChargeMotion.lean) · [给定自由解的角度数据](../PenalizedMigration/ChargePanel.lean) · [对指定初值的定理](../PenalizedMigration/ChargeFinal.lean)

这里所需的是一个严格迁移的例子。对同一初值，无需针对不同的 $\lambda$ 分别求近似轨道、做误差传播或估计可解时间。以下给出的参数窗口是存在性结论，未计算最优宽度。

## 1. 把长度惩罚并入演化变量

先使用保持空间速度为常数的坐标，设 $X_x=\rho e^{i\theta}$，$dt/d\sigma=\rho^4$。令 $v=\theta_x$，$w=\theta_{xx}$，$\mu=\lambda\rho^2$。记周期平均为 $\langle\cdot\rangle$，令 $\mathcal P g$ 为 $g-\langle g\rangle$ 的零均值周期原函数。定义

$$
S=w^2-\tfrac12 v^4+\mu v^2,\quad m=\langle S\rangle,\qquad
U=\mathcal P S-vw,\quad W=-v_{xx}-\tfrac12v^3+\mu v.
$$

直接微分得到 $U_x-vW=-m$。由 $X_\sigma=\rho(UT+WN)$ 及混合偏导交换得到封闭系统

$$
\begin{aligned}
\theta_\sigma&=-\theta_{xxxx}-\tfrac52v^2w+v\mathcal P S+\mu w,\\
\mu_\sigma&=-2\mu m,\qquad \rho_\sigma=-\rho m.
\end{aligned}
$$

前两式不含 $\rho$。在得到解以后用 $\rho(\sigma)=r\exp(-\int_0^\sigma m)$ 恢复长度因子，便有 $\mu/\rho^2=\mu(0)/r^2$。这也解释了定理中出现的无量纲组合。

[系统](../PenalizedMigration/ChargeSystem.lean) · [曲线速度的相容性](../PenalizedMigration/ChargeFlux.lean) · [常数比值](../PenalizedMigration/ChargeRadius.lean)

## 2. 在整个给定区间上使用一次逆函数定理

把 $\theta$ 的傅里叶系数乘以 $1+n^2$，把 $\mu$ 放入第二个分量的零频。对固定 $0<h<\infty$，两个分量均放在 $\ell^1(\mathbb Z;C([0,h];\mathbb C))$ 中，取实 Banach 空间结构。若 $z$ 表示这两个分量，方程可写为

$$
\mathcal R(z)=z-\mathcal K F(z)=\text{由初值生成的齐次解},\qquad
(\mathcal K a)_n(\sigma)=(1+n^2)\int_0^\sigma e^{-n^4(\sigma-u)}a_n(u)\,du .
$$

$F$ 只涉及有界的傅里叶乘子和卷积，是光滑映射。关键性质是每个时刻的输出只用到同一时刻的输入。因此 $DF(z)$ 与时间上的标量乘法可交换。实际只需用到 $B_d a(\sigma)=e^{-d^2\sigma}a(\sigma)$，其中 $d\ge1$。在有限区间上 $B_d$ 可逆，而且

$$
\|B_d\mathcal K B_d^{-1}\|
\le\sup_{n\in\mathbb Z}\frac{1+n^2}{n^4+d^2}
\le\frac2d.
$$

选 $d\ge\max(1,4\|DF(z)\|)$，就有 $\|B_d\mathcal K DF(z)B_d^{-1}\|\le1/2$。于是 $D\mathcal R(z)$ 在每个点可逆。再对连接任意两个候选解的线段取同一个足够大的 $d$，用中值不等式即得 $\mathcal R$ 单射。其像开，逆映射光滑。这里没有断言任意初值都能在任意长度的区间上求解。已知一条解，就能把初值在其附近扰动，并保留整段时间。

[指数权](../PenalizedMigration/ChargeWeight.lean) · [逐时性](../PenalizedMigration/ChargeLocal.lean) · [可逆性](../PenalizedMigration/ChargeJacobian.lean) · [单射与光滑逆](../PenalizedMigration/ChargeInverse.lean)

## 3. 从系数回到纯法向流

自由轨道对应 $\mu(0)=0$。令 $\mu(0)=a$，对 $a$ 和空间平移同时应用光滑逆。平移协变性与唯一性说明，对平移参数的各阶微分就是空间微分。共轭对称性给出实解。由演化方程递推得到内部所有时间导数。各阶导数连续延拓到闭区间，利用凸域上的导数延拓定理得到两端的单侧光滑性。恢复 $\rho$ 后，依照 $\rho(UT+WN)$ 移动标记点，再积分 $X_x$ 恢复整个平面位置。标记点的处理决定曲线到底在哪个半平面。周期两端的速度相同，因此初始闭合在演化中保持。

接着解一维方程 $Z_\sigma=-U(\sigma,Z)$，$Z(0,x)=x$。其空间导数是一个正的指数函数，且 $Z(\sigma,x+2\pi)=Z(\sigma,x)+2\pi$。复合 $X(\sigma,Z(\sigma,x))$ 后切向项消去。用 $d\sigma/dt=\rho^{-4}$ 回到物理时间，得到开头的方程。这里复用长度增长项目中的一维常微分方程引理。使用的是任意光滑周期速度场的结论。

[实解族](../PenalizedMigration/ChargeFamily.lean) · [空间与时间正则性](../PenalizedMigration/ChargeJets.lean) · [位置恢复](../PenalizedMigration/ChargePlane.lean) · [周期保持](../PenalizedMigration/ChargeClosed.lean) · [材料坐标](../PenalizedMigration/ChargeLabels.lean) · [物理演化](../PenalizedMigration/ChargePhysical.lean) · [初始时刻的方程](../PenalizedMigration/ChargeBoundaryLaw.lean)

## 4. 严格不等式与缩放

末端高度在 $(a,x)$ 上连续。一个空间周期紧，故 $a=0$ 时全体高度严格为负，推出对某个 $\epsilon>0$ 和所有 $|a|<\epsilon$ 同样成立。类似地，观察时刻可略微提前，落在解的光滑时间区间内。把初始标记点与速度常数同时乘以 $c>0$，固定 $a$，则整个归一化平面轨道乘以 $c$。物理惩罚系数恰为 $a/(cr)^2$。令 $a=\lambda(cr)^2$ 即得结论。

[紧性](../PenalizedMigration/ChargeTube.lean) · [精确缩放](../PenalizedMigration/ChargeScaling.lean)

## 5. 核验范围

定理的解析部分不依赖数值判定。在具体例子中，初始速度为 $8$，指定的小区间内有唯一满足闭合条件的参数。自由迁移所需的 454 段系数检验只用一次。具体例子与这个解析传递定理的验证边界分开记录。这里证明解存在直至严格迁移发生以后，无需假定惩罚流长期存在，也没有由此推出所有惩罚流的长期行为。
