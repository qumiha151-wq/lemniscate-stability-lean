# 圆形极限附近相邻振荡的积分判据

[非圆极限的轴比](../Eccentric/README.zh.md)已经确定。圆形处三次漂移的整周期平均自动为零，需比较相邻振荡才能得到更多信息。本组证明[`no_multiple`](../../SolitonClassification/Limits/NoMultiple.lean)，它的输入是相位方程的周期轨道及两条零积分条件。

## 判据

设两载荷、应力和两个常系数组成的五维状态沿整条实轴一致趋近

$$
(0,q,1,1,0),\qquad q^2=3\gamma .
$$

相位频率趋于无穷，周期为正整数个快速振荡，周期在相位时间里有有限极限。假设小参数和两个放大后的外力误差都趋于零，并且从当前起点与下一振荡起点计算的[校正积分](../../SolitonClassification/Limits/CircleTest.lean)都为零。则不可能每条轨道都在一次振荡后尚未重复。这里允许两条相邻轨道的距离以任意速度趋于零。

## 为什么可以不预先固定尺度

记 $P$ 为在圆形处 $\mathcal S(0,q)/(iq)$ 的实值。在二阶校正量除以 $\varepsilon^2$ 后，再加上 $\frac32P e^{2i\psi}$。当应力方向转过 $\pi$ 的整数倍时，它在两端的取值相同。这样，[被积函数的相位平均](../../SolitonClassification/Limits/CenteredFlux.lean)在无外力时变成

$$
m e^{2i\psi}\left(\frac{\mathcal S(x,y)}w-i P y\right).
$$

它在圆形状态恰好为零，故对轨道作一阶变化时，时钟速度和应力方向的导数都乘以零。[`linear_mean`](../../SolitonClassification/Limits/ProjectedDerivative.lean)对任意角度变化量证明了这一点。

设两个载荷和应力的归一化差为 $U,V,R$，并记 $B=V-qR/2,\ C=V+qR/2,\ \lambda=2q/3$。由[线性方程](../../SolitonClassification/Limits/CircleModes.lean)

$$
U'=-\lambda B,\qquad B'=\lambda U,\qquad C'=0 .
$$

于是 $e^{-i\lambda t}(U+iB)$ 为[非零常数](../../SolitonClassification/Limits/CircleResonance.lean)，而 $e^{-i\lambda t}(U-iB)$ 与 $e^{-i\lambda t}C$ 的[周期积分都为零](../../SolitonClassification/Limits/OscillatoryModes.lean)。尺度分量 $C$ 可以一直保留。常数项系数就是 $Q(0)<0$。所以[线性化后的积分非零](../../SolitonClassification/Limits/CircleObstruction.lean)。

另一方面，[角度差的恢复](../../SolitonClassification/Limits/RecoveredAngles.lean)和[相位速度的变化](../../SolitonClassification/Limits/PhaseContrast.lean)使[局部平均化定理](../MixedFlux/README.zh.md)可用于相邻轨道的归一化差。两次零积分相减并放大后仍为零，与前述计算矛盾。整个论证只比较真实轨道的两个起点，无需构造全部附近初值的返回映射。

[实际曲线的两个起点和换元](../AxisChoice/README.zh.md)已经核验，由此可排除其余支撑族的圆形极限。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Limits.ResponseAudit`。本组 23 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 735 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Limits/ResponseAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits` 中 4368 个声明，其中 3346 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
