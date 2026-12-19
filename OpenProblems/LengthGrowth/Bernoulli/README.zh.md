# 用惯性矩检验长度增长

[低能量入口](Entry.zh.md) · [邻域内的耗散](Contraction.zh.md) · [实际流的收缩](Evolution.zh.md) · [两种极限形状](Orientation.zh.md) · [主要判据](BernoulliFlow/MomentCriterion.lean) · [演化公式](BernoulliFlow/MomentLaw.lean) · [核验记录](verification.json) · [返回长度专题](../../Topics.zh.md#长度增长)

设一条闭浸入曲线沿自由弹性流作纯法向运动。每个时刻从位置中减去弧长质心，记所得向量为 $X$，弧长为 $s$，长度为 $L$，单位切向和法向为 $T,N$，有向曲率为 $k$。考虑

$$
E=\frac12\int k^2\,ds,\qquad I=\int |X|^2\,ds,\qquad H=E^3 I.
$$

**沿全时解，$H$ 在充分晚的时刻有界，当且仅当 $L(t)=O(t^{1/4})$。** 这个判据不限制转数。[证明](BernoulliFlow/MomentGrowth.lean)使用两侧估计

$$
\frac{(EL)^2}{2}\le H\le\frac{(EL)^3}{4\pi^2}.
$$

下界来自伸缩变分和柯西不等式，上界来自弧长质心条件和 Wirtinger 不等式。已验证的[对数增长反例](../LengthGrowth/ActualFlow/SmoothOutcome.lean)说明 $H$ 无法对所有闭浸入解都单调下降。

## 为什么选双扭线作比较

写 $P=X\cdot N$，$F=k_{ss}+k^3/2$，$A=E/(3I)$，并定义

$$
G=k|X|^2+3P,\qquad J=F-A(k|X|^2-2P).
$$

[移动质心的求导](BernoulliFlow/MovingMoment.lean)和[伸缩恒等式](BernoulliFlow/Scales.lean)给出

$$
I'=\int F(k|X|^2-2P)\,ds,\qquad
H'=-3E^2 I\,D,\qquad
D=\int FJ\,ds=\int(J^2+A GJ)\,ds.
$$

对[标准双扭线](BernoulliFlow/Lemniscate.lean) $\beta(v)=\sin v/(1+i\cos v)$，记一周长度为 $\ell$。将它放大 $r>0$ 倍，任选旋转和弧长起点。[精确计算](BernoulliFlow/ReferenceLaw.lean)得到

$$
G=J=0,\qquad A_0=\frac{3}{2r^4},\qquad
E_0=\frac{18\pi}{r\ell},\qquad I_0=\frac{4\pi r^3}{\ell},\qquad H_0=\frac{23328\pi^4}{\ell^4}.
$$

## 只用位置、切向和曲率的充分条件

选上面任意一条等长的比较曲线 $Y$，其切向、曲率为 $T_0,K$。令 $z=X-Y$，$h=k-K$，$v=|T-T_0|^2$。由[周期分部积分](BernoulliFlow/VirtualWork.lean)和[比较公式](BernoulliFlow/Calibration.lean)，

$$
E-E_0+A_0(I-I_0)=\int\left[\frac{h^2}{2}+A_0|z|^2+
\left(\frac{Kh}{2}-\frac{K^2}{6}\right)v\right]ds.
$$

再记

$$
C=h^2+2A|z|^2+2(A-A_0)Y\cdot z+
\left(\frac{A|X|^2}{2}-\frac{5K^2}{12}-\frac{Kh}{2}-\frac{3h^2}{4}\right)v .
$$

由[法向变分](BernoulliFlow/LocalCost.lean)可得 $\int J(z\cdot N)\,ds=\int C\,ds$。对任意实数 $b$ 配方得到

$$
D\ \ge\ A b\int C\,ds-\frac{A^2}{4}\int(G-b\,z\cdot N)^2\,ds.
$$

若从某时刻起每个切片都能选到 $Y,b$ 使右侧非负，就有四次根长度上界。对违反该上界的全时解，存在任意晚的时刻使 $D<0$，此时所有选择都失败。这两条结论分别是 [growth_test 和 obstruction](BernoulliFlow/MomentCriterion.lean)。

要从一个初始邻域推出双扭线收敛，还需在该邻域内控制上式右侧，并证明解不会离开邻域。

## 核验

保留仓库的相对目录，在本目录使用 Lean 4.33.1 运行 `lake build BernoulliFlow`。17 个模块已无警告编译，含依赖共 367 个模块。复用的依赖已核对源码、编译对象及直接依赖的 SHA-256。[公理检查](BernoulliFlow/MomentAudit.lean)覆盖本命名空间的 269 个声明，其中 216 个为定理，只允许 `propext`、`Classical.choice` 和 `Quot.sound`。
