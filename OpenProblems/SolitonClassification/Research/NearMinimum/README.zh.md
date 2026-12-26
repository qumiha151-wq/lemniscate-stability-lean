# 近最短闭解的分类

[长度余项与转数](../LengthExcess/README.zh.md) · [分类论文第四部分](../HighStress/RotatingExpanders.tex) · [早期推导](../HighStress/NearMinimumClassification.md) · [自相似解总览](../../README.md)

记 $A^2$ 为最大应力，$L$ 为所给闭合周期的弧长。这里研究 $A\to\infty$ 且 $L-\Lambda_* A\to0$ 的解。由[最短周期判据](../PrimitiveWindow/README.zh.md)，这样的周期最终都是最短正周期。[转数公式](../WindingLaw/README.zh.md)还给出了两种端点符号组合与转数的对应关系。

## 分类定理

[定理陈述与读法](../NearMinimumClassification/README.zh.md) · [Lean 总定理](../../SolitonClassification/NearMinimum/NearMinimumClassification.lean) · [按奇偶选取代表](../../SolitonClassification/NearMinimum/UnsignedRepresentative.lean)

在 $a^2+b^2=1$ 的尺度下，按两侧首次截面之间振荡段的曲率零点数 $n$ 分类。对所有充分大的 $n$，允许相似、反射及弧长重参数化后，每个标号恰有一个代表。

| 标号 | 代表 | 转数和对称性 |
| --- | --- | --- |
| 奇数 | 旋转膨胀解 | 转数为零，中心对称，经过中心两次，整周期有 $n+1$ 个曲率零点 |
| 偶数 | 纯膨胀解 | 绝对转数为一，关于直线对称，旋转系数恰为零 |

两族都达到尖锐的对数余项系数。存在固定的 $\eta>0$ 和 $R$，使得 $A\ge R$、$L-\Lambda_*A\le\eta$ 的每个归一化周期都恰有一个这样的标号。这里的计数排除截面端点，偶数标号没有被当作全周期计数。

## 已在 Lean 中核验的步骤

| 证明与核验记录 | 结论 |
| --- | --- |
| [回程中心标记](../UniqueMark/README.zh.md) | 径向内段有唯一的切向载荷零点。验证标记位置、原尺度初值和有界弧长窗口的直线极限。 |
| [两端径向估计](../TransitionCoordinates/README.zh.md) | 从中心到径向内点的全段一致极限，以及与振荡坐标的精确换算。 |
| [两端首次截面](../RadialCuts/README.zh.md) | 证明式（2）。一次选定两端符号，对每个充分小的截面高度给出真实弧长、截面值和径向全段的显式误差界。 |
| [振荡弧的精确计数](../CountedWave/README.zh.md) | 证明式（3）。两端相位和由真实拐点数决定，端点符号给出奇偶性。 |
| [相位和四个参数的极限](../SharedPhase/README.zh.md) | 完成第 1 节。验证式（4）及从首次截面起的一致相位极限，证明半相位点在整条振荡弧上唯一。 |
| [双侧边值问题与角度能量法](../BoundaryPair/README.zh.md) | 接通式（5）和（6），用两个单调量证明线性化角度的唯一性和正响应。 |
| [径向加权估计](../ExponentialControl/README.zh.md) | 证明式（7）对所有实际候选成立。直接分离出旋转项及两端的指数衰减，给出角度积分的显式尾界。 |
| [变区间差分与轴向衰减](../InteriorDecay/README.zh.md) | 推导实际候选解之间的精确差分方程和时钟伸缩系数，证明第四分量的有界性与内段衰减。 |
| [两端极限与差分方程](../EndpointVariations/README.zh.md) | 在同一子列上提取两端差分，并证明中心直线、冻结轨道及对应的线性化方程。 |
| [截面差分刚性](../TerminalRigidity/README.zh.md) | 证明两条弧的截面差分比归一化距离小一阶，给出整个冻结窗口的显式差分极限。 |
| [中心角度与两端积分](../RadialAngle/README.zh.md) | 恢复弧长方程并核验两侧的能量判据，证明同一有向截面的实际转角极限相同。 |
| [径向部分的四个差分量](../RadialResponse/README.zh.md) | 转角差商只由中心贡献。两半径、旋转参数和相对转角的归一化差分不能同时趋于零。 |
| [同一计数的两种可能](../MarkedAlternative/README.zh.md) | 直接从实际曲线构造比较尺度。中心数据相同则全局重合，否则提取非零的四个差分量。 |
| [立方根相位下的符号比较](../OscillatorPulse/README.zh.md) | 证明正耦合方程的终点符号判据，用一个振子恒等式给出正积分下界。 |
| [同相位的差分方程](../WaveDifferences/README.zh.md) | 用三次原函数校正转角，分离四条差分方程中的可积误差。 |
| [单条波段的界如何控制差分](../PhasePropagation/README.zh.md) | 用首次接触证明长区间的一致界，得到两组符号响应以及角度差分衰减。 |
| [四条匹配关系的刚性](../CutWaveBridge/README.zh.md) | 证明两个半径、螺距和转角差的变化都必须消失，给出与径向非平凡差分相矛盾的条件。 |
| [物理曲线上的导数和匹配](../PhaseMeeting/README.zh.md) | 从带驱动弧长方程推出四条相位演化式，从同一几何位置和周期性推出四条匹配式。 |
| [半相位定位与精确相遇](../HalfPhaseMatch/README.zh.md) | 用质量极限定位两侧终点，再用相位和与单射性推出精确的有向参数等式。 |
| [正则区间与端点力](../VanishingHalfLoad/README.zh.md) | 两侧相位在固定弧长后严格递增，半相位处切向力趋于零。 |
| [单侧波形的统一估计](../IndividualBounds/README.zh.md) | 由固定弧长处的数据给出振幅及其倒数、修正横向量和相位速度的界。 |
| [固定弧长处的相位与转角](../FixedArclength/README.zh.md) | 用轨迹比较和振子轨道的局部逆，证明相位与转角的归一化差趋于零。 |
| [有符号零点计数下的唯一性](../SignedUniqueness/README.zh.md) | 两列实际曲线若截面、出发符号及振荡段零点数相同，则最终逐项全等。 |
| [纯膨胀解的半周期构造](../HalfCycleScale/README.zh.md) | 对所有充分大的半周期指标得到反射闭合、转数为一的原始纯膨胀解。 |
| [纯膨胀的最优系数](../HalfCycleSharp/README.zh.md) | 由投影恒等式和反射截点得到尖锐长度渐近式，绝对误差趋于零。 |
| [偶数标号](../EvenWaveCount/README.zh.md) | 统一中心标记和首次到达截面，验证纯膨胀分支的振荡段恰有两倍半周期指标个零点。 |
| [奇偶两族的统一标号](../WaveRepresentatives/README.zh.md) | 在同一截面高度上构造两族代表，旋转族的整周期计数比振荡段多一。 |
| [穷尽性与固定窗口](../Exhaustion/README.zh.md) | 任意近极小序列最终落在两族中，固定误差窗口内相同带符号标号决定同一条曲线。 |
| [标号的内在性](../IntrinsicLabel/README.zh.md) | 单位生成元、最小周期与中心标记的唯一性保证振荡段计数在图像相似和弧长反向下不变。 |
| [分类总定理](../NearMinimumClassification/README.zh.md) | 每个充分大的振荡段标号恰有一个相似类，同时给出序列和固定窗口结论。 |

## 核验范围

证明在实际解序列之间作同相位比较。若同标号有不同解，把差归一化并取极限，线性匹配方程迫使极限差为零，与归一化矛盾。这样可以直接得到分类，无需为周围整族试探数据另证一致可微性。
