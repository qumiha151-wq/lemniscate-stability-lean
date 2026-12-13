# 闭曲线迁移的单一残差估计

原例子沿用同一条闭曲线和同一组时刻。改动发生在误差证明里。过去要把每段残差按空间频率分组，分别控制对闭合条件和位置的影响。现在每段只要一个角残差均方根。原始表中有 3,312 个分带记录，新的传播程序不读取这些记录，也省去了整张 reduced_tube 表。

[Lean 汇总定理](../../../Migration/LaurentSlabEstimate.lean) · [英文论证](ElementaryTube.md) · [七表复算](check_tube.py) · [精确输出](result.json) · [项目审计](Verification.json)

## 为什么可以合并

令 $R$ 为一个时间半段内的角方程残差，已乘上该段的归一化时长 $h$。空间使用周期 $2\pi$ 和归一化测度 $dx/(2\pi)$。法向量 $N$ 满足 $|N|=1$。写 $D$ 为减去均值后再取均值为零的周期原函数的算子。

闭合误差只使用 $NR$ 的常数项，位置误差使用 $D(NR)$。它们在傅里叶展开中占据互不相交的频率。对非零整数 $n$，取原函数将振幅除以 $|n|\ge 1$。因此一次 Parseval 恒等式给出

$$
 |\langle NR\rangle|^2 + \|D(NR)\|_2^2 \le \|R\|_2^2.
$$

[Lean 证明](../../../Migration/LaurentNormalPrimitive.lean)同时构造了原函数。该估计对任意连续的单位复数场成立，也允许法向量随时间改变。空间频率的数量不出现在常数里。

## 同一条估计怎样处理时间端点

把半段的局部时间记为 $\xi\in[-1,1]$。设时间多项式的次数不超过 $J$，把 $\xi=\cos u$ 代入后，记

$$
 F(u)=\|R(\cos u)\|_2^2,\qquad
 S=\frac1\pi\int_0^\pi F(u)\,du,\qquad
 A^2\ge\frac12\int_{-1}^1\|R(\xi)\|_2^2\,d\xi.
$$

两次 Parseval 恒等式说明 $S$ 恰好是时间和空间全部 Laurent 系数的模平方和。时间频率最多有 $m=2J+1$ 个，柯西不等式给出 $F\le mS$。

平均值 $S$ 与 $A^2$ 使用的时间权重不同。令 $d=\pi/(2m)$，在左半区间使用 $\sin u\ge 2u/\pi$，得到

$$
 (1-m\sin u) F(u)\le mS\max(1-u/d,0).
$$

右半区间用反射后的同一估计。两个三角形的总面积只有 $\pi S/2$。移项即得

$$
 \pi S\le 4m A^2.
$$

这是对任意次数的估计。[平方和恒等式](../../../Migration/LaurentTorusEnergy.lean) · [端点三角形](../../../Migration/LaurentEndpointWeight.lean) · [一般次数的换元定理](../../../Migration/LaurentInverseTime.lean)

本例角度的时间次数至多 16，非线性最高五次，因此 $J=80$ 可以覆盖所有半段。[非线性残差的次数](../../../Migration/LaurentElasticSymbol.lean)和[原函数及残差的逐点公式](../../../Migration/LaurentElasticEvaluation.lean)均已由 Lean 核验。设 $E(\xi)=\|R(\xi)\|_2$，则

$$
 \frac12\int_{-1}^{1}E(\xi)\,d\xi\le A,\qquad
 \sup_\xi E(\xi)\le195 A.
$$

第一项直接来自均方根。只有局部平滑估计中带时间奇性的部分需要第二项。若以后从系数直接计算 $S$，[另一入口](../../../Migration/LaurentSourceBudget.lean)允许以单次平方和检验代替时间求积。

## 几何误差和最终余量

原函数 $DH$ 的均值为零，导数由 $2\|H\|_\infty$ 控制。于是只需使用 $4\pi<16$ 就能控制它在整圈上的最大值。这里 $H=w^2-v^4/2$，其中 $v,w$ 是角度前两阶空间导数。由此，三个点态导数上界已经足够估计闭合投影的附加代价。[原函数上界](../../../Migration/LaurentPrimitiveCap.lean) · [几何法向误差](../../../Migration/LaurentShapeLoad.lean) · [第四阶导数的控制](../../../Migration/LaurentFourthCap.lean)

七份输入表和[已有的两端估计](../EndpointQuadrature/README.md)给出下列保守界。沿用原来坐标，分隔直线为 $y=9/40=0.225$。

| 量 | 有理数复算给出的界 |
| --- | ---: |
| 初始最高点 | $\le 0.221511600508519392$ |
| 终点位置误差 | $\le 0.000001667748885293$ |
| 扣除误差后的终点最低点 | $\ge 0.232166193220222354$ |
| 两条曲线的竖直间隔 | $\ge 0.010654592711702962$ |

作同一个刚体运动 $(x,y)\mapsto(-x,9/40-y)$ 后，初始曲线完全在横轴之上，终点曲线完全在横轴之下。

## 复核范围

- Lean 已经核验每段通用的解析定理，包括角残差、闭合投影和误差上界之间的关系。它们要求输入数据满足文中列出的假设。
- 在本目录用标准 Python 3 运行 `python check_tube.py` 即可核验 454 个半段的标量递推。脚本在内存中解码七份原始表，核对 SHA-256，再用有理数和向上舍入计算。原表带有历史记录，脚本只使用需要的字段。
- 此次复算使用既有角残差均方根。原始求积及卷积、Riccati 证书、平滑常数、参考曲线的端点界和从重启解族到真实流的完整衔接，仍有部分在 Lean 之外。[首个实际物理时间段](../QuarterFirstPhysical.md)已从具体初值构造。整条迁移轨道尚未在 Lean 中无条件构造。
