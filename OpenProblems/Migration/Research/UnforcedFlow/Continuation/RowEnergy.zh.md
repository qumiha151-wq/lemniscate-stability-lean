# 用正频率系数计算能量

写 $Q(t,x)=2\operatorname{Re}\sum_{l\ge0}c_l(t)e^{i(2l+1)x}$。这里只用有限个非零系数。把正负频率配对后，正交性给出

$$
 \frac1{2\pi}\int_0^{2\pi}|Q|^2\,dx=2\sum_{l\ge0}|c_l|^2.
$$

[频率互异性](../../../Migration/RowEnergyModes.lean)保证没有两行落在同一频率上。[帕塞瓦尔等式](../../../Migration/RowEnergyParseval.lean)中的因子 2 来自共轭的一对频率。

把空间二阶导数的时间展开写成两个端点的线性插值，加上从二阶起的切比雪夫余项。端点是凸组合，余项的每个时间权重绝对值不超过 4。因此均方根满足

$$
 \|Q(s,\cdot)\|_{\rm rms}
 \leq \max(\|Q(0,\cdot)\|_{\rm rms},\|Q(1,\cdot)\|_{\rm rms})
         +4\sum_{j\ge2}\|Q_j\|_{\rm rms}.
$$

[三角不等式](../../../Migration/RowEnergyNorm.lean)和[逐行求和](../../../Migration/RowEnergyTail.lean)只用一次系数平方和。整数 $N$ 的平方根统一用 $\lfloor\sqrt N\rfloor+1$ 从上方估计，完全平方数也留出一个整数单位。把分母恢复后，最初那一段的闭合修正再加一次 $\delta$ 即可。[最终能量上界](../../../Migration/RowEnergyFinal.lean)

这一方法不需要对时间取样，也不需要额外计算两个多项式的完整乘积。
