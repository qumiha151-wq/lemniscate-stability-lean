# 任意内点应力比与转角下界的可达性

给定 $0<t<1$，[`prescribed`](../../SolitonClassification/Reflection/SharpDeparture.lean) 构造一列闭合纯膨胀子。**每个充分大的整数 $j$ 都有一条**，包括 $t$ 取角度函数 $F$ 唯一极小点的情形。峰值应力趋于无穷，最小应力与峰值之比趋于 $t^2$。

每条曲线在首次闭合时转数为 $m_j$，恰含 $q_j$ 个最小支撑周期。每个支撑周期有 $2j$ 个简单拐点，总数为 $2jq_j$。其中 $q_j\ge j$ 且 $|2m_j-q_j|=1$。因此每周期的转角 $\alpha_j=2\pi m_j/q_j$ 趋于 $\pi$，并且

$$
j^2\left(\frac{\alpha_j}{\pi}-1\right)\to F(t),\qquad
\frac{j^2}{q_j}\to |F(t)|.
$$

取 $t$ 为唯一极小点，[`sharp`](../../SolitonClassification/Reflection/SharpDeparture.lean) 给出[有界支撑转角公式](../BoundedAngle/README.zh.md)的下界在极限中达到。这里的有界转角指每个最小支撑周期的转角。整条闭曲线的转数可以趋于无穷。

## 为什么临界值也能取到

1. [角度函数](../Oscillator/README.zh.md)是单射变量的二次多项式。一个水平至多有两个原像，所以[任意小区间内都有两个不同的角度值](../../SolitonClassification/Reflection/LocalVariation.lean)。这一步无需除以导数。
2. 在这两个值之间取非零数 $d$，用最接近 $j^2/|d|$ 的奇数 $q$。从 $\pi(1\pm1/q)$ 选取对应的符号，[缩放后的目标值](../../SolitonClassification/Reflection/InteriorGrid.lean)趋于 $d$。两端实际角度的收敛和[介值定理](../../SolitonClassification/Reflection/NearbyClosure.lean)给出精确闭合参数。
3. 对每个 $j$ 选一个距 $t$ 不超过可行距离下确界加 $1/(j+1)$ 的参数。[这样选出的整列收敛](../../SolitonClassification/Reflection/FullIndexSelection.lean)，无需对临界点另取子列。
4. [接回实际反射解](../../SolitonClassification/Reflection/FreeShooting.lean)，验证[峰值、应力比和最小周期](../../SolitonClassification/Reflection/MeasuredLaps.lean)，最后用 $|2m_j-q_j|=1$ 得到[第二个极限](../../SolitonClassification/Reflection/CountedShift.lean)。

本页的轴比参数由极限应力比定义。位置曲线在[逐渐扩大的相位区间内一致收敛到椭圆](../EllipseImage/README.zh.md)。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Reflection.AllRatiosAudit`。本组 12 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1185 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Reflection/AllRatiosAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Selected.Family.Reflection.Axes` 中 58 个声明，其中 42 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
