# 初始位置条件的精确解

[主定理 closed_initial](../../LengthGrowth/ActualFlow/ArcConcrete.lean) 给出一族随外力 Lipschitz 变化的解。演化使用[移动区间的参考方程](MovingInverse.md)，初始转角和位置已经使用完整的非线性公式。这里尚未对原曲率方程求不动点，也没有假定参考方程的解就是闭曲线流。

## 用末端切向作投影

在长度 $R\ge1$ 的弧上令
$$
P_f(x)=\int_x^R f(r)\,dr,\qquad Q(k)=\int_0^R\cos P_k(x)\,dx .
$$
从原点出发的弧满足 $Q=X(R)\cdot T(R)$，与初始切向的选择无关。对已构造的旋转剖面，这一等式和尾部估计见 [ArcOrigin](../../LengthGrowth/ActualFlow/ArcOrigin.lean)。

取连续曲率 $k$，假设在后半段 $k=1$，且 $\int_0^R |k-1|\le D$。对任意可积扰动 $f$，交换积分次序给出
$$
Q(k+f)=Q(k)+\int_0^R c(s)f(s)\,ds+E(f),\qquad
c(s)=-\int_0^s\sin P_k(x)\,dx.
$$
对 $\cos P_k$ 求导，分离出 $k-1$，就有 $|c|\le2+D$。在后半段 $c(s)=C-\cos(R-s)$。这样可以直接用[两个初始积分的联合求解](JointObservations.md)。这些结论分别见 [ArcSensor](../../LengthGrowth/ActualFlow/ArcSensor.lean) 和 [ArcExpand](../../LengthGrowth/ActualFlow/ArcExpand.lean)。

## 为什么只需再调整一个实数

用 $I=(g,h_1,h_2)$ 表示外力、转角增量、位置增量，令
$$
m(I)=\sqrt R\,\|g\|+\max(|h_1|,|h_2|).
$$
[初始迹的估计](../../LengthGrowth/ActualFlow/ArcMass.lean) 给出 $\|f(I)-f(J)\|_1\le A\,m(I-J)$，其中 $A$ 与长度无关。余弦余项满足
$$
 |E(f)-E(j)|\le R(\|f\|_1+\|j\|_1)\|f-j\|_1.
$$
因此只要 $m(I)\le (8A^2 R)^{-1}$，在 $|s|\le m(I)$ 内，连续函数
$$
s\longmapsto s+E\big(f(g,h_1,h_2+s)\big)
$$
的两个端点异号或为零。中值定理给出根，余项的差值估计还给出 $|s(I)-s(J)|\le m(I-J)$。[ArcAdjust](../../LengthGrowth/ActualFlow/ArcAdjust.lean) 包含存在和唯一性估计。[exact_initial](../../LengthGrowth/ActualFlow/ArcMain.lean) 证明调整后的曲率总积分增加 $h_1$，位置投影精确增加 $h_2$。该步骤不需要数值求根。

## 代入实际剖面

取 $k_R=1+\zeta_R(U-1)$，其中 $\zeta_R$ 在 $x\le R/8$ 恒为一、在 $x\ge R/5$ 恒为零。[截断估计](../../LengthGrowth/ActualFlow/ArcTruncate.lean) 和 [ArcBase](../../LengthGrowth/ActualFlow/ArcBase.lean) 表明，对于任意固定 $\rho>0$，充分长的弧满足
$$
|Q(k_R)|\le \frac{8}{10^{10}} e^{-(R-112)/8}
 +\frac{2R^2}{10^{10}} e^{-(R/8-112)/8}\le\frac{\rho}{2R}.
$$
在零转数构造中，取 $h=(0,-Q(k_R))$。只要 $\sqrt R\,\|g\|\le \rho/(2R)$，就可同时保持初始转角和实现 $Q(k_R+f)=0$。这里 $\rho$ 由上面的统一估计选取。零转数的反射本身不要求四分之一段的转角为 $\pi$ 的整数倍。

[Response](../../LengthGrowth/ActualFlow/ArcResponse.lean) 把结果写成外力到解的映射。它控制场、连续时间迹与两个显式修正的系数，对外力的 Lipschitz 常数至多为 $2K$，与 $R$ 无关。外力为零时，解的相应范数至多为 $2K |Q(k_R)|/\sqrt R$。

## 两端共享一个截断

[TwinPhase](../../LengthGrowth/ActualFlow/TwinPhase.lean) 处理任意整数转数的初始几何。设 $R-R'=n\pi$，$R'\ge R/2$，负侧取同一截断剖面的奇反射。两边转角之差恰为 $n\pi$。又因为接在两终点之间的是圆弧，
$$
Q_R(k_R)=\cos(n\pi)\,Q_{R'}(k_R).
$$
所以带符号的位置和恰为 $2Q_R(k_R)$。这消去了分别截断产生的初始角度误差。完整的双端演化仍须在全过渡区间求解。

[Lean 核验记录](ExactPositionVerification.json) · [闭流研究稿](LogarithmicClosedFlow.md) · [任意转数研究稿](AllTurning.md)
