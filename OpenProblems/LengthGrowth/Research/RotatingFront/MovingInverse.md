# 移动区间上的加权弱右逆

[Lean 主定理 moving_inverse](../../LengthGrowth/ActualFlow/JoinInverse.lean) 与[上一阶段的分量方程](MovingProjection.md)合起来，给出一个可直接作用在移动区间上的有界线性求解器。定理已经消去了两个辅助半轴解，非局部项只读取拼接后的函数。

## 定理

存在经验证的实际剖面 $a$，其旋转速度 $0<\omega<1/8$。对任意 $\varepsilon>0$，存在 $0<\eta<\min(\varepsilon,1/8)$ 以及常数 $N\ge1,C>0$。它们适用于**所有**初始长度 $\ell\ge N$。令 $L(t)=\ell+\omega t$，区间为 $0<x<L(t)$，$t>0$。

给定加权外力 $g$，求解器返回六个已乘上 $e^{\eta t}$ 的实分量，记作 $U_0,\ldots,U_4,V$，分别表示零至四阶空间导数和固定 $x$ 下的时间导数。令 $\zeta_L(x)=\chi(4x/L)$，其中 $\chi$ 为[已验证的光滑截断](../../LengthGrowth/ActualFlow/JoinCutoff.lean)。内部几乎处处有

$$
 V+U_4+\tfrac52 U_2+2U_0+\omega U_1-\zeta_L(x)\mathcal K_a[U](t,x)
     =\operatorname{Re}g(t,x).
$$

$\mathcal K_a$ 由剖面的一组实际系数乘以 $U_0,U_1,U_2$，再加上单侧积分项构成，见 [defectAt](../../LengthGrowth/ActualFlow/JoinDefect.lean)。单侧核在 $r\ge x$ 时为零，因此即使方程中出现空间积分，仍只需当前区间的数据。输入输出采用复 $L^2$ 空间和实部投影，对任意实值外力均给出上式的实值解。

[Regular 和 Estimate](../../LengthGrowth/ActualFlow/JoinStrong.lean) 包含下列结论。

* 对几乎每个时间，$U_0$ 具有四阶空间弱导数 $U_1,\ldots,U_4$。边界条件为 $U_0(0)=U_2(0)=0$ 和 $U_1(L)=U_3(L)=0$，端点取连续代表。
* 在移动区域内，$\partial_t U_0=V+\eta U_0$ 按分布成立。测试函数可以同时依赖 $t,x$。
* 六个分量均在移动区间外补零。先在区间内求导，再分别补零，因而不会在移动端点引入跳跃的分布导数。
* $U_0,U_1,U_2$ 各有连续到初始时刻的空间 $L^2$ 值代表。对每个 $t\ge 0$ 和每个 $0\le j\le4$，有

$$
 \|U_j\|_{L^2_{t,x}}+\|V\|_{L^2_{t,x}}
       +\max_{0\le i\le 2}\|U_i(t)\|_{L^2_x}\le C\|g\|_{L^2_{t,x}}.
$$

[JoinInitial](../../LengthGrowth/ActualFlow/JoinInitial.lean) 将正时间的连续代表和初始迹写成外力的有界实线性算子。整条曲线在初始时刻的几何闭合条件还需单独施加。

## 弱时间导数的关键步骤

取任意[测试函数](../../LengthGrowth/ActualFlow/JoinTest.lean) $\varphi(t,x)$。右端坐标 $y=L(t)-x$ 下，测试函数变成 $\chi_L(y)\varphi(t,L(t)-y)$。固定 $y$ 求导将产生 $\omega\chi_L\varphi_x$。因为 $\partial_y\varphi(t,L-y)=-\varphi_x(t,L-y)$，一次分部积分就将这一项转到 $\omega\partial_y(\chi_L u)$ 上。测试函数在边界为零，所以没有剩余边界项。

[JoinTestLift](../../LengthGrowth/ActualFlow/JoinTestLift.lean) 将测试函数提升到空间 $L^2$，并证明其时间可微。[JoinWeak](../../LengthGrowth/ActualFlow/JoinWeak.lean) 对向量值测试函数证明弱分部积分。[JoinTransfer](../../LengthGrowth/ActualFlow/JoinTransfer.lean)、[JoinBalance](../../LengthGrowth/ActualFlow/JoinBalance.lean) 和 [JoinTime](../../LengthGrowth/ActualFlow/JoinTime.lean) 完成反射坐标下的积分换元及消项。这个证明只用半轴解已有的弱正则性。

空间方向的论证见 [JoinSpace](../../LengthGrowth/ActualFlow/JoinSpace.lean) 和 [JoinRegular](../../LengthGrowth/ActualFlow/JoinRegular.lean)。[JoinTraced](../../LengthGrowth/ActualFlow/JoinTraced.lean) 将连续代表与时空场对应，[JoinSize](../../LengthGrowth/ActualFlow/JoinSize.lean) 验证常数对 $\ell$ 一致。

## 与原研究稿的关系

这里完成了[研究稿](LogarithmicClosedFlow.md)式（10）对所构造解的估计，以及式（11）在新参考算子上的版本。新算子只在中心保留完整的非局部线性化。它与截断曲率的精确线性化之间的差，需要在剩余方程中估计。非线性求解、几何闭合和从弱解重构光滑闭曲线流不属于本定理的结论。

[本次 Lean 审计记录](MovingInverseVerification.json)
