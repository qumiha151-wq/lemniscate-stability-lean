# 按实际缩放弧长观察到的椭圆

以相似中心为平面原点，选定反射起点和方向。记 $A_j^2=\max |S_j|$，并以原曲线的弧长 $s$ 定义 $\tau=s/A_j$。对每个 $0<a<1$，[`all_ellipses`](../../SolitonClassification/Reflection/PhysicalEllipse.lean) 构造一列闭合纯膨胀子。在每个有界的 $\tau$ 区间上，

$$
\frac{X_j(A_j\tau)}{A_j}\longrightarrow
D(\sin\xi,-a\cos\xi),\qquad
\tau=\frac{1}{\omega_0}\int_0^\xi\sqrt{\cos^2 x+a^2\sin^2 x}\,dx
$$

一致成立。积分方程[唯一确定](../../SolitonClassification/Reflection/EllipticTime.lean) $\xi$。取 $\xi=\pi$ 得到的时间是[最小支撑周期除以 $A_j$ 的极限](../../SolitonClassification/Reflection/LapDuration.lean)。

| 同一列解上的其他结论 | 整个首次闭合周期的图像 |
| --- | --- |
| 任意轴比 $a$，分母趋于无穷，[应力比与转角公式](../AllRatios/README.zh.md)成立 | [闭圆环](../WholeImages/README.zh.md) |
| 选定轴比 $t_*$，[`embedded_ellipse`](../../SolitonClassification/Reflection/PhysicalEllipse.lean) 给出转数一、有 $4j$ 个简单拐点的嵌入曲线 | 半轴为 $D,Dt_*$ 的椭圆周线 |

## 为什么只能说位置收敛

每条曲线按 $\tau$ 走时[速度为一](../../SolitonClassification/Reflection/ActualDrawing.lean)。极限曲线的[速度是 $\gamma<1$](../../SolitonClassification/Reflection/MacroscopicSpeed.lean)。由反三角不等式，导数之间的距离至少为 $1-\gamma>0$，甚至在不同参数点作比较也一样。因此位置虽一致逼近，导数连逐点收敛到极限曲线的导数都不成立。

## 换参证明

1. 将速度写成一个随相位变化的周期函数在快相位处的取值。极限时整个周期函数退化为常数。[先估计周期函数的范数](../../SolitonClassification/Reflection/ClockWaves.lean)，再取值，得到[整条实轴上的速度换算系数一致收敛](../../SolitonClassification/Reflection/UniformSpeed.lean)。
2. 由中值估计，[弧长读数的误差](../../SolitonClassification/Reflection/ClocksTogether.lean)不超过相位参数绝对值乘以速度换算系数的最大误差。
3. [极限时钟](../../SolitonClassification/Reflection/ScaledArcClock.lean)严格递增且满射。用实际曲线的单位速度控制换参带来的位置误差，再用[相位参数下的收敛](../EllipseImage/README.zh.md)，就得到[缩放弧长下的局部一致收敛](../../SolitonClassification/Reflection/ScaledArclength.lean)。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Reflection.ArcEllipseAudit`。本组 13 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1218 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Reflection/ArcEllipseAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Selected.Family.Reflection.Timing` 中 107 个声明，其中 90 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
