# 一段起伏怎样推动整条闭曲线

[五页中文导读源码](Guide.zh.tex) · [英文解析研究稿](Simple.tex) · [自由流核验](../EmbeddedMigration/verification.json) · [带惩罚核验](../../../PenalizedMigration/Research/EmbeddedPenalty/verification.json)

Miura 和 Wheeler 在[第 1.2 节](https://arxiv.org/abs/2404.12619)问，闭曲线做自由弹性流时，能否从一条直线的一侧整体移到另一侧。要让最后一点也越过直线，只控制重心还不够。

**给定任意正初始长度和间隔，自由流可以从无自交的初始闭曲线出发整体越线。** 带正长度惩罚时，给定有界系数区间，间隔与初始长度之比仍可以任意大。初始长度取充分小即可。两项结论都允许后来的曲线有自交。

| 想核对的结论 | 证明 | Lean 定理 |
| --- | --- | --- |
| 自由流的任意间隔与给定长度 | [主定理导读](../EmbeddedMigration/README.zh.md) | [`embedded_gap`](../../Migration/Carrier/WeightedOval/EmbeddedMigration.lean) |
| 指定任意非零转数，多重覆盖按总长度计算 | [转数与长度](../FreeMigration/README.zh.md) | [`prescribed`](../../Migration/Carrier/WeightedOval/FreeMigration.lean) |
| 整条曲线最低高度的首项 | [第 7 节](../ExactMinimum/README.zh.md) | [`actual`](../../Migration/Carrier/MinimumHeight/ExactMinimum.lean) |
| 自然转数为正一，初始能量与嵌入时长的极限 | [第 13 节](../NaturalFamily/README.zh.md) | [`natural_family`](../../Migration/Carrier/Orientation/NaturalFamily.lean) |
| 有界惩罚区间上共用初值、时间和严格余量 | [正惩罚问题](../../../PenalizedMigration/Research/EmbeddedPenalty/README.zh.md) | [`crossing`](../../../PenalizedMigration/PenalizedMigration/Carrier/EmbeddedPenalty.lean) |
| 同时指定能量长度乘积和间隔比的下限 | [充分小的长度](../../../PenalizedMigration/Research/PenaltyEnergy/README.zh.md) | [`high_family`](../../../PenalizedMigration/PenalizedMigration/Carrier/PenaltyEnergy.lean) |

第 7 节从[两段运动的接续](../ActualReference/README.zh.md)出发，用[加权局部比较](../DiskComparison/README.zh.md)和[实际初始积分界](../InitialOutline/README.zh.md)证明整条曲线严格越线。一个圆盘里只需一个精确周期图解，可以同时比较朝向相反的两段弧。第 8 至 13 节再用一条实际自由流实现两次观察。

## 按证明步骤查找

<details>
<summary>周期波、长时间近似与宏观方程（第 8 至 10 节）</summary>

## 平稳波与后续步骤

第 8 节研究组成闭曲线的一个小波。下表按证明依赖顺序排列。[定理入口与各组核验记录](WaveChecks.zh.md)可逐项查看。

| 已验证的结论 | 方法 |
| --- | --- |
| [单位速平稳波](../StationaryWave/README.zh.md) | 用正则相位穿过竖直切线，证明横坐标严格递增。 |
| [负指数为一](../CellIndex/README.zh.md) | 一条约束下配平方，曲率本身给出负方向。 |
| [四个雅可比场](../JacobiModes/README.zh.md) | 由线性化应力逐次积分，周期核只有两个平移方向。 |
| [周期逆与平均矩阵](../PeriodicInverse/README.zh.md) | 两个矩条件刻画可解性，正交解唯一，正则性提高四阶。 |
| [定量谱隙](../BlochGap/README.zh.md) | 二次差分消去全部齐次解，特征值模长下界正比于乘子到 $1$ 的距离平方。 |
| [唯一的负特征方向](../GroundMode/README.zh.md) | 由负指数得到极大化序列的一致收敛，并从周期逆构造光滑单位特征函数。 |
| [负特征方向上的角宽](../AngleSide/README.zh.md) | 直接对整个周期的最大角差求导，得到正则且角宽小于 $\pi$ 的扰动曲线。 |
| [弯曲能量的二阶变化](../GraphEnergy/README.zh.md) | 对实际弧长元求导，得到 $E''(0)=\int vJv$，并证明能量与角宽同时下降。 |
| [角宽屏障与平稳波取等](../EnergyBarrier/README.zh.md) | 对任意正速度参数证明屏障不等式，并控制低于阈值的演化。 |
| [耗散下界与拉直](../Straightening/README.zh.md) | 一个全周期乘子给出耗散常数，并在耗散律下推出指数衰减与切向量一致收敛。 |
| [法向速度方程推出拉直](../FrozenStress/README.zh.md) | 固定参考时刻的应力推导第一变分，在给定全时流上证明四个极限。 |
| [法向力线性化和真实初值](../GraphLinearization/README.zh.md) | 对实际法向力求导得到 $J$，再把负特征扰动的坐标直接代入拉直判据。 |

## 第 10 节的长时间近似解与线性化

| 问题 | Lean 证明 |
| --- | --- |
| 如何使一阶误差逐点消失？ | [法向力恒等式](../ForceIdentity/README.zh.md) · [显式向量修正](../FirstCorrection/README.zh.md) |
| 能否在整段时间控制误差？ | [光滑系数](../SmoothRemainder/README.zh.md) · [闭合、速度上下界和各阶空间误差](../LongApproximation/README.zh.md) |
| 线性化的主项是什么？ | [平移投影与慢方程](../TranslationProjection/README.zh.md) · [冻结法向图与雅可比算子](../FrozenVariation/README.zh.md) |
| 变系数与冻结值相差多少？ | [完整微分的算子范数估计](../OperatorEstimate/README.zh.md) |
| 平移的一阶导数会放大误差吗？ | [平移方向的低阶项和二次误差](../TranslationColumns/README.zh.md) |
| 提升后还剩哪些高阶项？ | [平移扰动的完整导数](../MovingHorizontal/README.zh.md) |
| 慢变量变化后如何控制法向误差？ | [法向扰动的完整导数](../MovingVertical/README.zh.md) |
| 恢复原方程后如何合并两个方向？ | [原法向误差的完整线性化](../PhysicalLinearization/README.zh.md) |

## 第 10.3 节的谱估计

| 问题 | Lean 证明 |
| --- | --- |
| 怎样控制两种基下的系数绝对和？ | [不用特征值计数的双向换基估计](../TwoWay/README.zh.md) |
| 怎样从微分方程得到系数估计？ | [准周期方程的傅里叶矩阵](../CellMatrix/README.zh.md) |
| 具体曲率系数和两个平移方向如何处理？ | [雅可比算子的双向估计与谱隙](../JacobiSystem/README.zh.md) |
| 怎样构造谱分解所需的紧算子？ | [傅里叶矩阵的紧自伴逆算子](../SelfAdjointShift/README.zh.md) |
| 平方可积的特征向量怎样恢复为经典解？ | [光滑雅可比特征基的存在与一致估计](../CompleteJacobi/README.zh.md) |
| 删去零特征值是否等于消去平移矩？ | [换基互逆与周期投影](../PeriodicProjection/README.zh.md) |

## 时间积分与式 (10.8)

| 问题 | Lean 证明 |
| --- | --- |
| 怎样同时控制正向与反向的时间核？ | [用紧参数区间统一估计时间核](../Propagator/README.zh.md) |
| 一个输入频率怎样产生所有输出频率？ | [单个慢频率的精确积分解](../ImpulseEquation/README.zh.md) |
| 常数会随长时间区间放大吗？ | [单个频率的时间估计与四阶增益](../FourthGain/README.zh.md) |
| 连续输入与一般 $L^1$ 输入怎样共用一个解？ | [一般时间输入的共同解算子](../CommonBounds/README.zh.md) |
| 怎样合成无限多个慢频率的响应？ | [任意慢频率输入的演化方程](../SlowSuperposition/README.zh.md) |
| 时间导数的估计也需要谱隙吗？ | [两种时间范数下的同一逆算子](../ChannelAgreement/README.zh.md) |
| 合成所有谱值会损失四阶增益吗？ | [全部谱值的加权估计](../SpectralSuperposition/README.zh.md) |
| 变系数乘法怎样穿过无穷谱展开？ | [从谱方程回到傅里叶方程](../RestoreEquation/README.zh.md) |
| 谱乘法怎样还原成原四阶算子？ | [式 (10.8) 的两个右端和四阶算子](../FrozenEquation/README.zh.md) |
| 完整的冻结频率右逆和三个一致估计在哪里？ | [式 (10.8) 的共同线性右逆](../FrozenInverse/README.zh.md) |

## 第 10 节的长周期方程

| 问题 | Lean 证明 |
| --- | --- |
| 物理频率重合时怎样求和？ | [从两个空间变量回到长周期曲线](../LineMultiplier/README.zh.md) |
| 不截断高频也能控制微分误差吗？ | [平移相位与实际微分的误差](../PhysicalError/README.zh.md) |
| 非中心频率还需要分组和截断吗？ | [每个非中心余数类的一致误差界](../Noncentral/README.zh.md) |
| 余数类数目会放大误差吗？ | [不同余数类怎样合并](../ApproxAssembly/README.zh.md) |
| 所有非中心频率加在一起能得到什么？ | [非中心输入的共同近似右逆](../HighInverse/README.zh.md) |
| 中心部分怎样处理求解后产生的高频？ | [中心输入与可逆频率权重](../SmoothingOrders/README.zh.md) |
| 去掉权重后，代回方程会产生哪些误差？ | [中心微观方程只有两项误差](../CentralResidual/README.zh.md) |
| 中心部分的估计常数会随频带变窄而增大吗？ | [中心微观方程的共同近似右逆](../CenterInverse/README.zh.md) |

## 第 9 节的宏观方程

| 问题 | Lean 证明 |
| --- | --- |
| 怎样排除在时间两端为零的非零伴随解？ | [用带权能量证明伴随方程的唯一性](../AdjointUniqueness/README.zh.md) |
| 如何从自由端点测试推出时间正则性和两个端点值？ | [两次时间积分给出连续的伴随解](../ClassicalAdjoint/README.zh.md) |
| 一阶增益为什么足以重建伴随解及其混合导数？ | [从一阶频率增益到伴随解的空间正则性](../VanishingColumns/README.zh.md) |
| 变系数微分算子转置后，多出来的项都能控制吗？ | [核对具体二阶系统的伴随方程](../AdjointControl/README.zh.md) |
| 怎样从任意有界泛函得到所需的快速衰减？ | [统一零频率的近似逆和一阶误差增益](../TrialEquation/README.zh.md) |
| 怎样避免逐个选择缺失方向的基和核的补空间？ | [从可解右端的稠密性构造有界线性右逆](../KernelApproximation/README.zh.md) |
| 单个频率的时间采样能否控制整个误差算子？ | [从逐个频率到整个余项算子](../TotalAdjoint/README.zh.md) |
| 排除所有障碍后，如何得到对任意连续输入都有效的线性解算子？ | [连续时间输入的精确自由端点右逆](../ContinuousInverse/README.zh.md) |
| 时间可积与连续输入能否共用同一个精确右逆？ | [对角主部下的共同右逆与式（9.1）](../InverseEstimates/README.zh.md) |
| 旋转基底前，能否把逐个系数的时间积分方程还原为点值方程？ | [傅里叶积分方程与时空点值方程](../VectorReadout/README.zh.md) |
| 时变基底如何影响二阶空间导数和一阶时间导数？ | [时变矩阵的乘积法则与傅里叶乘子估计](../MatrixTimeDeriv/README.zh.md) |
| 主方向随时空变化时，怎样还原原坐标中的方程？ | [从主方向回到原坐标的连续右逆](../FrameContinuous/README.zh.md) |
| 能否在变化的主方向下同时证明式（9.1）的三项估计？ | [变化主方向下的自由端右逆](../OrthogonalSystem/README.zh.md) |
| 实际相位律的线性化满足第 9 节的条件吗？ | [相位方程的两个主方向与共同右逆](../PhaseInverse/README.zh.md) |

## 移动周期上的精确右逆

| 问题 | Lean 证明 |
| --- | --- |
| 时间区间增长到原来的 $n^2/\kappa$ 倍，右逆估计会损失多少？ | [从宏观时间回到物理时间](../DilationInverse/README.zh.md) |
| 宏观右逆给出的解能否逐点实现指定的平移轮廓？ | [宏观右逆与实际法向主项](../TranslationSource/README.zh.md) |
| 怎样从微观投影中准确提取两个平移分量？ | [两个固定频率恢复全部平移分量](../TranslationInput/README.zh.md) |
| 能否用原始双频率输入统一控制平移方向的解？ | [物理时间中的平移方程](../TranslationSolver/README.zh.md) |
| 平滑平移方向后，能否控制六阶导数与方程误差？ | [长周期水平位移的高阶估计](../HorizontalCandidate/README.zh.md) |
| 两个平移分量与微观补空间能否恢复整个中心频带？ | [中心频带的标量误差](../CenterBalance/README.zh.md) |
| 怎样把中心和非中心解放回同一个长周期？ | [全频率的主项近似右逆](../PhysicalParametrix/README.zh.md) |
| 怎样把小误差消去并保留所有导数估计？ | [两种时间范数下同时消去误差](../SimultaneousRepair/README.zh.md) |
| 什么条件保证完整方程仍有共同的精确右逆？ | [对低阶扰动一致的精确右逆](../PerturbedInverse/README.zh.md) |
| 双周期系数限制到长周期后，能否保留二阶误差？ | [原始近似曲线在加权傅里叶范数中的误差](../DefectSeries/README.zh.md) |
| 原始四组余项是否全部满足精确求逆的条件？ | [移动周期单元的系数方程右逆](../MovingCellInverse/README.zh.md) |
| 如何从复系数方程恢复法向微分中的每一项？ | [实值法向方程的逐点还原](../PointwiseInverse/README.zh.md) |
| 傅里叶级数能否给出真正的空间导数和时间导数？ | [线性方程的周期函数解](../InteriorResponse/README.zh.md) |
| 能否用这些有限阶导数直接验证原几何方程的方向导数？ | [原法向方程的方向导数右逆](../GeometricInverse/README.zh.md) |

## 背景解与联合收缩

| 问题 | Lean 证明 |
| --- | --- |
| 如何用乘积差抵消时间积分中的周期数？ | [合并处理慢背景和局部扰动](../CoupledProduct/README.zh.md) |
| 两项修正能否使用同一个完备空间和一次收缩？ | [慢背景与局部扰动的联合不动点](../CoupledSolve/README.zh.md) |
| 怎样消去未知速度的分母，同时保留求逆时的一阶导数？ | [与原误差同一阶的多项式方程](../PolynomialDefect/README.zh.md) |
| 怎样得到与长周期和时间区间无关的余项估计？ | [多项式非线性余项的统一界](../PolynomialEstimate/README.zh.md) |
| 右逆的哪些分量提供强估计，怎样控制水平斜率？ | [右逆输出的 24 个实分量](../PairedCoordinates/README.zh.md) |
| 水平斜率的损失为什么只影响第一个几何量？ | [五个几何量的联合估计](../FiveBounds/README.zh.md) |
| 如何从给定相位构造满足原法向方程的周期曲线？ | [长周期上的精确背景解](../ExactBackground/README.zh.md) |
| 怎样保留平移并控制精确解的位置和切向？ | [精确解的位置、平移与切向误差](../PhysicalProfile/README.zh.md) |
| 什么时候精确解没有自交，长度怎样收敛？ | [初始简单性和长度极限](../HistoryGeometry/README.zh.md) |

</details>

<details>
<summary>微观波的拉直、两次比较与光滑接续（第 11 至 12 节）</summary>

## 第 12 节的单周期分支与长时间演化

| 问题 | Lean 证明 |
| --- | --- |
| 振幅展开的所有高阶系数能用同一个估计求解吗？ | [离开驻波时各阶系数的统一逆](../ClassicalInverse/README.zh.md) |
| 所有高阶项如何在同一个收敛范围内相乘并求和？ | [联合振幅级数的完备空间与线性解](../SeriesResponse/README.zh.md) |
| 如何证明沿负特征方向的非线性展开收敛？ | [单周期不稳定方向上的收敛展开](../UnstableExpansion/README.zh.md) |
| 六个级数如何给出真正满足演化方程的曲线？ | [从收敛展开得到单周期古解](../AncientCell/README.zh.md) |
| 二阶余项会不会破坏宽度和能量的严格下降？ | [非线性古解越过严格拉直阈值](../SubcriticalExit/README.zh.md) |
| 怎样避免事先指定几百阶导数？ | [从单个收敛展开得到任意阶正则性](../SmoothBranch/README.zh.md) |
| 怎样在全部负时间上控制式（12.1）的混合导数？ | [单周期古解的任意阶指数衰减](../AncientDecay/README.zh.md) |
| 能否精确指定末端负模投影并保持二阶误差？ | [精确指定末端负模投影](../PrescribedExit/README.zh.md) |
| 时间区间增长到周期数平方时，怎样保持系数范数有界？ | [长周期上的双相位展开与时间积分](../LocalizedExpansion/README.zh.md) |
| 如何将古解按变化的切向量旋转并缩放时间？ | [长周期曲线上的实际离开项](../ReleaseBounds/README.zh.md) |
| 误差的变化为什么比位移多一个逆周期因子？ | [冻结抵消与额外的逆周期因子](../LocalizedDefect/README.zh.md) |
| 怎样在实际轨道上恢复原始速度分母？ | [原始几何方程的两组估计](../PhysicalEstimates/README.zh.md) |
| 如何固定离开振幅并在整个长时间区间解出真实法向运动？ | [一次收缩同时得到两条精确轨道](../ExactRelease/README.zh.md) |
| 加入实际离开项后，初始简单性和长度极限是否保留？ | [离开轨道的初始嵌入与长度极限](../EmbeddedRelease/README.zh.md) |
| 终点也能逐阶控制微观位置的误差吗？ | [长时间轨道的高阶空间展开](../SpatialProfile/README.zh.md) |
| 指定单周期投影后，能否在同一条轨道上验证式（12.8）？ | [指定投影的长时间轨道与式（12.8）](../RealizedProfile/README.zh.md) |

## 第 11 节与离开后的比较

| 问题 | Lean 证明 |
| --- | --- |
| 怎样把单周期运动放回变化的慢曲线？ | [把法向方程写成向量方程](../UniformGauge/README.zh.md) |
| 在慢曲线上求导会积累多大误差？ | [长周期参考曲线的导数误差](../ReferenceJets/README.zh.md) |
| 分母随周期变化时怎样保持误差阶？ | [傅里叶误差的四则运算](../TrackingAlgebra/README.zh.md) |
| 完整的向量方程还有多大误差？ | [从五个输入到向量误差](../VectorDefect/README.zh.md) |
| 怎样得到原法向误差的空间 Hölder 界？ | [原法向误差的统一估计](../GeometricError/README.zh.md) |
| 前一段运动的估计怎样带到下一区间？ | [从真实末态保留两组斜率](../LinkedHistories/README.zh.md) |
| 能否在第一段比较开始时令位置差严格为零？ | [与真实末态逐点相等的参考运动](../ComparisonInput/README.zh.md) |

## 第 11 节中的四阶求解器

| 问题 | Lean 证明 |
| --- | --- |
| 常系数求解时四阶导数的估计能否取系数 1？ | [常系数四阶方程的精确求解](../ConstantInverse/README.zh.md) |
| 怎样同时选取适用于所有长周期的截断次数？ | [变系数的统一幂次估计](../PrincipalMultiplier/README.zh.md) |
| 沿曲线变化的主系数能否使用一个统一的解算子估计？ | [变系数四阶方程的统一右逆](../VariableInverse/README.zh.md) |

## 第 11 节中的非线性修正

| 问题 | Lean 证明 |
| --- | --- |
| 非线性余项的哪一部分必须足够小？ | [四阶项与低阶项的差值估计](../NonlinearDifference/README.zh.md) |
| 参考曲线与真实初值重合时，怎样解出非线性修正？ | [零初值差的非线性修正](../UniformCorrection/README.zh.md) |
| 从真实末态能否得到固定微观时间内的精确运动？ | [第一段比较的精确演化](../FirstComparison/README.zh.md) |

## 第 11 节中的宏观比较

| 问题 | Lean 证明 |
| --- | --- |
| 放大后高阶导数很大，怎样控制整个时间段的斜率？ | [由时间积分控制整个时间段](../StrongInverse/README.zh.md) |
| 怎样处理高阶导数的乘积，同时保留短时间内的衰减？ | [高频相消时仍有效的乘积估计](../GradedEmbeddingLaw/README.zh.md) |
| 怎样把解算子的界用于四阶导数和斜率倒数？ | [曲线导数和倒数](../GradedJets/README.zh.md) |
| 带高频的扰动能否使整个曲率方程的余项足够小？ | [非线性余项的临界估计](../CriticalBound/README.zh.md) |
| 初始五阶范数可能很大，能否只用一阶傅里叶小量控制位置和斜率？ | [非零初值的一阶稳定性](../LowTraceStability/README.zh.md) |
| 怎样验证放大后的真实末态满足一阶傅里叶小量？ | [第一段末态的宏观初值](../TraceHandoff/README.zh.md) |
| 给定光滑参考流，怎样让扰动解精确满足原法向方程？ | [第二段比较的精确演化](../SecondComparison/README.zh.md) |
| 两段衔接之后，能否用最早那条曲线的实际长度衡量分离？ | [同一条初始曲线上的严格分离](../CommonUnits/README.zh.md) |

## 三段轨道的接缝

| 问题 | Lean 证明 |
| --- | --- |
| 端点取值是否等于各段趋近接缝时的极限？ | [到时间端点的联合正则性](../TracedComparisons/README.zh.md) |
| 怎样把三段拼成一条五阶空间导数连续的曲线？ | [同一时钟上的一条浸入曲线](../AssembledFamily/README.zh.md) |
| 两段速度可能有跳跃，法向速度在接缝时刻是否还有双侧导数定义？ | [接缝时刻的法向速度](../NormalPassages/README.zh.md) |
| 怎样在原切向速度可能跳跃时求弧长的时间导数？ | [弧长变化与接缝](../ArclengthRate/README.zh.md) |
| 如何选择弧长坐标的原点，使接缝处的整个速度向量连续？ | [等速运动与连续速度](../BalancedMotion/README.zh.md) |
| 能否只用新曲线写出速度，同时保留原始长度、嵌入性和分隔余量？ | [等速方程与严格间隙](../EqualPassage/README.zh.md) |

## 正时间的光滑性

| 问题 | Lean 证明 |
| --- | --- |
| 如何把切向积分中的四阶导数消掉？ | [四阶主项与三阶余项](../ThirdOrderBound/README.zh.md) |
| 只从五阶空间正则性出发，为什么以后每个时刻都具有任意阶空间导数？ | [正时间的任意阶空间正则性](../PositiveTimeSpace/README.zh.md) |
| 如何从所有阶的空间导数得到时间与空间的联合光滑性？ | [两个接缝处的联合光滑性](../JointRegularity/README.zh.md) |
| 如何消去切向速度，并由一次切换得到任意初始长度与间隔？ | [一次切换与任意大的相对间隔](../SingleSwitch/README.zh.md) |

## 单胞释放后的演化

| 问题 | Lean 证明 |
| --- | --- |
| 如何从单胞初值推出全局角度解和能量衰减？ | [带周期位移的单胞怎样延拓到所有正时间](../EternalAngle/README.zh.md) |
| 怎样恢复平面位置，并检查物理时间下的法向速度？ | [从周期角度解还原单胞运动](../PlaneMotion/README.zh.md) |
| 等速化后怎样保留初始能量和角度屏障？ | [从实际离开时的曲线启动单胞演化](../SubcriticalLaunch/README.zh.md) |
| 零时刻尚无联合光滑性时，能否构造光滑的空间标记？ | [在两种参数下消去切向速度](../TwoDrifts/README.zh.md) |
| 每个切点能否既保留初始标记，又在有限时间后恢复等速？ | [拼接为全时间光滑的自由单胞](../GlobalRelease/README.zh.md) |
| 时间趋于无穷时，怎样同时控制各阶空间导数？ | [任意长时间上的空间导数界](../UniformJets/README.zh.md) |
| 哪些量能连续延拓到倒数时间的零点？ | [相对角度的指数衰减](../InvertedProfile/README.zh.md) |
| 如何从相对角度恢复原坐标下的斜率，并控制全部混合导数？ | [等速单胞在时间无穷远处的光滑斜率](../ReciprocalFlow/README.zh.md) |
| 能否对所有采样次数同时证明单胞松弛？ | [单胞松弛条件自动成立](../AutomaticExit/README.zh.md) |

## 闭曲线的普通演化与初始时刻的正则性

| 问题 | Lean 证明 |
| --- | --- |
| 普通流的角度方程能否从非零转数的初值出发？ | [任意转角增量的局部演化](../LiftedLaunch/README.zh.md) |
| 非零转数怎样给出长度的上下界？ | [转数如何控制长度和时间](../WoundLength/README.zh.md) |
| 延拓时，哪些量决定下一段解的存在时间？ | [二阶能量与重启范数](../WoundSpectrum/README.zh.md) |
| 能否保留已有轨迹并到达给定的物理时间？ | [所有整数转数的角度延拓](../AngularHorizon/README.zh.md) |
| 角度增加一整圈时，重构的曲线为什么仍闭合？ | [从闭曲线到整数转数，再回到平面](../TurningReconstruction/README.zh.md) |
| 能否对所有正时刻选定同一条流并保留初始标签？ | [任意转数闭浸入的一条全局自由弹性流](../ClosedCurveFlow/README.zh.md) |
| 能否同时匹配任意多阶初始时间导数？ | [保持周期的光滑端点插值](../PeriodicBorel/README.zh.md) |
| 只在正时间知道运动方程，如何证明初始端点光滑？ | [从右侧演化得到双侧光滑延拓](../InitialCollar/README.zh.md) |
| 怎样避免逐项展开任意高阶时间导数？ | [方程怎样给出各阶端点导数](../SmoothTraces/README.zh.md) |
| 有了相位轨迹后，普通参考流是否还要额外假设？ | [任意光滑闭浸入的普通参考流](../ClosedReference/README.zh.md) |

</details>

<details>
<summary>周期起伏、慢热方程与切换高度（第 4、6 节）</summary>

## 第 4 节与第 6 节的两种周期图像

| 问题 | Lean 证明 |
| --- | --- |
| 怎样同时控制全部空间导数和非线性乘积？ | [半直线上衰减的傅里叶级数](../HalfLineProduct/README.zh.md) |
| 如何对初值和无穷远两种条件作统一估计？ | [时间方程的两个有界逆](../PathResolvers/README.zh.md) |
| 热方程与四阶方程能共用一个解算子吗？ | [三种线性演化的共同解算子](../LinearWaves/README.zh.md) |
| 怎样直接构造式 (6.2) 的解并核对法向速度？ | [半直线上的非线性周期图像](../PeriodicGraph/README.zh.md) |
| 图像演化会损失多少高度？ | [非线性图像的三次漂移与一致高度下界](../GraphFloor/README.zh.md) |
| 怎样求解高度和密度时间方向相反的方程？ | [相位周期问题的非线性解](../PeriodicPhase/README.zh.md) |
| 相位高度与普通图像接起来能否严格分离？ | [两段非线性周期图像的净增益](../PairedGraphs/README.zh.md) |

## 第 4 节的变振幅波列与物理误差

| 问题 | Lean 证明 |
| --- | --- |
| 波幅沿曲线变化时，怎样求解一阶修正？ | [变振幅相位波的一阶修正方程](../SlowEquations/README.zh.md) |
| 变振幅下的全部空间混合导数怎样控制？ | [缓变振幅下的一阶修正和混合导数](../PatchBounds/README.zh.md) |
| 如何同时控制高度余项和通量取散度后的余项？ | [高度和密度通量的一致二阶余项](../SignedRemainder/README.zh.md) |
| 如何在同一个振幅区间内求出非线性系数？ | [修正后的非线性高度和密度通量](../CorrectedFields/README.zh.md) |
| 高度残差里的一次项为什么恰好为零？ | [高度方程的一阶抵消与二阶误差](../VerticalResidual/README.zh.md) |
| 密度通量取散度后还能保留二阶误差吗？ | [密度方程的二阶误差与正平方根](../DensityResidual/README.zh.md) |
| 沿实际角变量取值时，两个导数如何合并？ | [代入实际角变量后的高度和通量](../PhysicalFields/README.zh.md) |
| 时间缩放后，两条物理误差界为何相差一个波数因子？ | [式（4.6）的高度残差与密度积分](../IntegratedMass/README.zh.md) |
| 从任意光滑振幅形状出发，能同时得到误差界和切换高度吗？ | [内部波列的存在性与切换高度](../InteriorPulse/README.zh.md) |
| 交换时间与空间导数需要预先假定两种混合导数都存在吗？ | [混合导数交换与负时间衰减](../DecayingTerms/README.zh.md) |
| 对空间和波数倒数求导，会损失时间正则阶数吗？ | [时间正则性与三个方向的求导](../TemporalClosure/README.zh.md) |
| 高阶时间导数在切换点还能保留波数的二次增益吗？ | [任意阶时间导数下的二阶余项](../TemporalTaylor/README.zh.md) |
| 怎样从两个原方程同时证明任意阶时间正则性？ | [两个非线性时间方程的同时递推](../TimeBootstrap/README.zh.md) |
| 取任意阶快时间导数后，两个物理误差界仍然成立吗？ | [式（4.6）在任意阶快时间导数下的估计](../AllTimeOrders/README.zh.md) |

## 整圈反射与切换时刻的平均增益

| 问题 | Lean 证明 |
| --- | --- |
| 如何从任意小区间上的振幅得到整圈的正平均增益？ | [对称振幅与正的三阶平均增益](../CubicMean/README.zh.md) |
| 反射后如何保证通量和角导数在整圈上衔接？ | [整圈波形的光滑性、对称性与通量](../CircleSymmetry/README.zh.md) |
| 波列误差如何统一控制到所有角度和全部负时间？ | [整圈波列的两条物理误差界](../CircleErrors/README.zh.md) |
| 切换时刻的慢项平均值为什么为正？ | [切换时刻的整圈展开与正平均增益](../SwitchMean/README.zh.md) |
| 式（4.12）中每个场的时间导数带多少次频率因子？ | [快波列各场的时间导数](../FastProfiles/README.zh.md) |

## 快波列的时间傅里叶估计

| 问题 | Lean 证明 |
| --- | --- |
| 怎样跨过切换点保留任意指定阶导数与指数衰减？ | [用有限反射延拓负时间剖面](../PastExtension/README.zh.md) |
| 怎样让带权与不带权的傅里叶估计共用一组常数？ | [指数时间权与傅里叶乘子](../WeightedTransform/README.zh.md) |
| 如何从快时间估计得到一阶范数中的额外因子 1/n？ | [任意阶频率衰减和两种傅里叶界](../FastSpectrum/README.zh.md) |
| 两项物理误差为什么在各自的时间范数中都达到二次逆频率？ | [式（4.12）的逐点傅里叶界](../PulseSpectrum/README.zh.md) |
| 这些逐点界能否提升为整个角区间上的函数值估计？ | [连续函数空间中的式（4.12）](../PulseWindow/README.zh.md) |

## 慢热方程与转弯处的分离

| 问题 | Lean 证明 |
| --- | --- |
| 式（4.8）的奇对称分量能否在所有负时间维持间隔？ | [奇对称热解怎样保持两条分支分开](../OddHeat/README.zh.md) |
| 把任意偶对称背景与小误差加回去后，如何排除交点和零速度？ | [保持分离所需的误差条件](../SheetGap/README.zh.md) |
| 转弯处的表面奇点如何消去，厚度在远过去趋于什么值？ | [奇对称热解的斜率、厚度与第一谐波](../OddEstimates/README.zh.md) |
| 交错符号的反射延拓为什么能够保留厚度的正性？ | [保持正性的有限反射](../PositiveReflection/README.zh.md) |
| 正时间延拓后的厚度能否同时控制各阶导数并保持下界？ | [全实轴上的正厚度及其导数](../ExtendedThickness/README.zh.md) |
| 为什么厚度对数的每阶导数都能由一次总变差估计控制？ | [厚度对数的逐点界与积分界](../LogThickness/README.zh.md) |
| 怎样控制整个时间轴上厚度对数偏离极限值的积分？ | [厚度对数与共同极限的积分偏差](../LogDeviation/README.zh.md) |
| 原稿给定的各个小数指数能否同时满足厚度假设？ | [式（3.1）的厚度条件](../ThinWindow/README.zh.md) |

## 慢热解的频谱与局部抵消

| 问题 | Lean 证明 |
| --- | --- |
| 加权反射会怎样改变一个热模态的频谱？ | [热模态的精确傅里叶变换](../HeatMultiplier/README.zh.md) |
| 同一估计能否覆盖所有热衰减率和时间频率？ | [热模态的统一衰减与反演](../HeatSpectrum/README.zh.md) |
| 无穷多项空间模态能否在连续函数范数下反演？ | [热模态的绝对叠加与函数值反演](../Superposition/README.zh.md) |
| 奇热解的全局频谱界和转弯处的商怎样得到？ | [式（4.9）的全局傅里叶估计](../OddFields/README.zh.md) |
| 控制时间乘积时，为什么只损失一个对数因子？ | [第 3 节的时间卷积估计](../EnvelopeConvolution/README.zh.md) |
| 频率卷积反演后是否就是乘积，指数权怎样合并？ | [连续傅里叶密度的乘法](../FourierProduct/README.zh.md) |
| 乘积估计里的对数因子对热模态是必要的吗？ | [热模态乘积的无对数估计](../HeatIntegral/README.zh.md) |
| 加权平方差和它的时间导数能否同时达到指定幂次？ | [式（4.11）的无对数界](../WeightedSlopeSquare/README.zh.md) |
| 相邻空间频率相减时，能否保留完整的时间频率衰减？ | [热模态的任意阶空间频率差分](../HeatSymbolDifferences/README.zh.md) |
| 差分怎样恢复远离转弯处的角向抵消？ | [角向级数的分部求和](../AngularSummation/README.zh.md) |
| 远离转弯的区域上，能否同时把三个场的界降到 e 的量级？ | [式（4.9）的局部傅里叶估计](../LocalizedOddFields/README.zh.md) |

## 式（4.10）的两组偶热解

| 问题 | Lean 证明 |
| --- | --- |
| 偶热解在切换时刻能否精确恢复去均值的给定初值？ | [偶热解的初值重建](../EvenReconstruction/README.zh.md) |
| 切换时刻的热方程和除以正弦后的两端值怎样核对？ | [偶热解与两端的连续商](../EvenTurns/README.zh.md) |
| 怎样从余弦系数同时控制两组不同宽度的热解？ | [任意角宽下的偶热解傅里叶界](../EvenGlobalSpectrum/README.zh.md) |
| 高度和前两阶空间导数如何在远离转弯处共同多得到一个角宽因子？ | [偶热解的局部宽度增益](../EvenOffTurns/README.zh.md) |
| 窄支撑的初值为什么在每次相邻差分后多得到一个角宽因子？ | [缩放初值的系数差分](../LocalizedCoefficient/README.zh.md) |
| 文稿的具体抬升如何同时满足平均值和各阶热解界？ | [式（4.10）中两端抬升的全部估计](../LiftEstimates/README.zh.md) |

## 切换高度与修正误差

| 问题 | Lean 证明 |
| --- | --- |
| 为何可以留下局部增益的一半，并把另一半均匀分布到整条曲线上？ | [两个偶热解的平均值和一半增益](../HalfGain/README.zh.md) |
| 两项热修正对真实脉冲给出哪些估计，切换常数还差多少？ | [真实脉冲的两项热修正和切换常数](../PulseBalance/README.zh.md) |
| 常数项的极限是否为 m₀ / 12，能否压过薄层厚度？ | [切换高度的三阶主项和相对误差](../CubicShift/README.zh.md) |
| 实际背景曲线有多大分离余量，修正后何时仍保持简单？ | [整段过去时间的背景曲线与分离余量](../PastEmbedding/README.zh.md) |
| 同一修正半径如何同时留下分离余量和两阶导数预算？ | [从修正半径到式（4.2）的三个阈值](../CorrectionRadius/README.zh.md) |
| 加入快速余项后，怎样控制高度和斜率各自的上确界？ | [修正估计如何推出式（4.1）和（4.2）](../TerminalTarget/README.zh.md) |

## 修正方程与材料坐标

| 问题 | Lean 证明 |
| --- | --- |
| 怎样同时消去三个数据差分中的逆指数因子？ | [非线性修正的有限差分公式](../Polarization/README.zh.md) |
| 通量和质量公式在转弯点及切换时刻如何成立？ | [真实脉冲的质量与通量恒等式](../PulseIdentities/README.zh.md) |
| 三个热解与真实脉冲如何同时给出修正方程所用的系数？ | [背景高度、斜率和质量的共同方程](../BackgroundSystem/README.zh.md) |
| 修正方程中的解代回原式后，三条方程是否同时成立？ | [从修正方程返回式（2.1）](../ExactChart/README.zh.md) |
| 怎样从加权修正界推出两端速度、正质量和整周期单射？ | [两个加权界如何保证正质量和曲线简单](../ChartPositivity/README.zh.md) |
| 连续商怎样确定转弯点的导数和通量？ | [不在转弯点除以正弦的求导法](../TurnRegularity/README.zh.md) |
| 如何把角度方程的两个分量化成材料速度？ | [向量应力与材料速度](../AngularStress/README.zh.md) |
| 把材料周期改为 2π 时，物理时间需要怎样调整？ | [材料周期归一化后的精确时间因子](../MaterialRate/README.zh.md) |
| 不同时间和不同起点的整周期质量是否相同？ | [材料周期为什么与时间无关](../ConservedPeriod/README.zh.md) |
| 怎样同时得到标签的时间导数和空间导数？ | [单调材料标签和整周期逆映射](../MaterialLabels/README.zh.md) |
| 逆角度随时间怎样移动？ | [同时反演时间和材料坐标](../InverseAngles/README.zh.md) |
| 怎样把收缩尺度换算为物理时间？ | [以任意内部时刻为零点的物理时钟](../PhysicalClock/README.zh.md) |
| 物理时间下是否确实满足原相位方程？ | [从角度方程到精确材料演化](../MaterialEvolution/README.zh.md) |
| 能否省去全局斜率上界？ | [一个有界点就能保证整条相位曲线收缩](../ShrinkingHistory/README.zh.md) |
| 通量还要另证联合光滑和周期性吗？ | [由两个主场恢复全部通量](../AutomaticFlux/README.zh.md) |
| 四项背景在过去能否保持一个点有界？ | [具体修正方程如何给出收缩历史](../CorrectedHistory/README.zh.md) |
| 零时刻仅知二阶连续性时如何切换？ | [把切换时刻移到内部并保留两阶误差界](../InteriorSwitch/README.zh.md) |
| 总曲线的末端正则性如何从修正量推出？ | [四项背景至二阶的末端连续性](../ClosedTraces/README.zh.md) |
| 普通弹性流如何恢复原角度和放大尺度？ | [从角度修正到原参数的普通弹性流](../OrdinaryPassage/README.zh.md) |

</details>

<details>
<summary>折返点的线性逆、非线性修正与正则性（第 2 至 5 节）</summary>

## 第 2 节的固定空间与低频比较

| 问题 | Lean 证明 |
| --- | --- |
| 不同厚度的低频解如何比较？ | [从任意正厚度解直接提取公共质量主项](../CommonMass/README.zh.md) |
| 比较误差会依赖最小厚度吗？ | [两种厚度之间的统一误差](../ThicknessComparison/README.zh.md) |
| 第 3 节的实际频率窗口有多大余量？ | [低频差估计的幂次余量](../LowBand/README.zh.md) |
| 改变参数时要不要改变函数空间？ | [厚度与频率无关的公共定义域](../FixedDomain/README.zh.md) |
| 能否消去厚度变化带来的分母？ | [只含四个标量系数的算子](../ParameterOperator/README.zh.md) |
| 原周期方程与三行算子如何相互还原？ | [公共空间上的双射](../DomainEquivalence/README.zh.md) |
| 为何反复求导只需要同一个逆？ | [所有阶的对数厚度方程](../LogEquation/README.zh.md) |
| 厚度求导会在转弯点损失幂次吗？ | [两个变化项保持原有权重](../WeightPreservation/README.zh.md) |
| 各阶导数的对数损失可以统一写出吗？ | [对数厚度的阶乘估计](../LogarithmicBounds/README.zh.md) |
| 权重和倒数的导数如何一起控制？ | [变化权重的相对估计](../WeightFactors/README.zh.md) |
| 能否同时对实际输入、逆算子和输出权重求导？ | [五个输入与七个归一化输出](../NormalizedSymbol/README.zh.md) |
| 把随厚度变化的质量输入一起求导会多损失多少？ | [高频质量项与固定上半径](../FullMassBounds/README.zh.md) |
| 可否省去低频的第二个边值问题？ | [低频只需已有的周期逆](../ReducedPair/README.zh.md) |
| 厚度因子会在高阶求导时消失吗？ | [低频两个误差的全阶估计](../LowSymbolBounds/README.zh.md) |

## 第 3 节的时间频谱与连续合成

| 问题 | Lean 证明 |
| --- | --- |
| 怎样保留一阶的总变差界？ | [从厚度导数到时间导数](../CompositionBounds/README.zh.md) |
| 如何同时保留总变差和高阶频率衰减？ | [时间变换的两种频移估计](../ShiftKernelDecay/README.zh.md) |
| 七个归一化分量能否沿厚度曲线逐点还原？ | [两个周期逆的真实时间核](../HeatKernels/README.zh.md) |
| 控制任意频移权重具体需要求导多少次？ | [频移矩的明确导数阶数](../WeightedShift/README.zh.md) |
| 输入频率各有不同的时间核时，怎样交换积分？ | [依赖输入频率的乘子怎样合成](../ExactSuperposition/README.zh.md) |
| 输入和频移相消时还能获得高频增益吗？ | [时间频率权重与高频误差](../TransferEstimates/README.zh.md) |
| 怎样把各个输入频率上的实际解合成为同一个连续频谱？ | [时变频谱的逐点合成](../JointSynthesis/README.zh.md) |
| 两套空间逆算子的七个输出能否同时沿实际厚度合成？ | [七个输出的时变频谱](../FieldSynthesis/README.zh.md) |

## 高频方程与误差估计

| 问题 | Lean 证明 |
| --- | --- |
| 合成后能否保留高度的额外衰减，并控制质量的频移矩？ | [高频的高度与完整质量](../HighOutputs/README.zh.md) |
| 如何避免对每个输入频率上的空间解单独求时间导数？ | [时间微分与质量修正](../ShiftedTime/README.zh.md) |
| 换回时变半径后，质量的时间微分公式是否仍然精确？ | [实际半径下的质量修正](../MovingRadius/README.zh.md) |
| 换回半径并计入全部对数损失后，高频误差能有多小？ | [两个高频误差的最终幂次](../HighFrequencyGain/README.zh.md) |
| 如何让空间导数、反射对称性和端点条件同时通过时间频率积分？ | [整组空间解的一次积分](../CommonIntegral/README.zh.md) |
| 高频解在真实时间上满足哪些方程和端点条件？ | [高频近似右逆的三行方程](../HighSystem/README.zh.md) |

## 五项输入空间与高频解算子

| 问题 | Lean 证明 |
| --- | --- |
| 怎样将频谱的逐点估计用于反复求解与取极限？ | [连续频谱的完备空间](../FrequencySpace/README.zh.md) |
| 怎样把五项输入分成连续的高低频数据而不放大范数？ | [五项输入与连续的频率分解](../FiveInputs/README.zh.md) |
| 把五个频谱分别逆变换与组装后再积分，是否得到同一组数据？ | [时间域的三行数据](../PhysicalData/README.zh.md) |
| 频移造成的误差怎样重新作为五项输入，并保持范数小？ | [高频误差回到原输入空间](../HighResidual/README.zh.md) |
| 原五项空间上的高频误差是否为有界线性算子？ | [高频误差算子的范数](../HighOperator/README.zh.md) |
| 怎样把二阶导数、通量和差商的两个频谱分量明确写出？ | [解范数的十一个分量](../SolutionCoordinates/README.zh.md) |
| 方程、解的全部分量和两项误差能否由同一对有界线性算子给出？ | [高频近似右逆的联合定理](../HighSolutionOperator/README.zh.md) |
## 第 3 节的低频构造与质量修正

| 问题 | Lean 证明 |
| --- | --- |
| 怎样直接求解独立的高度方程，并保留两端的零斜率？ | [低频高度的周期求解器](../PeriodicSolver/README.zh.md) |
| 时变乘法多次改变频率后，怎样保留一次时间导数的界？ | [低频时间导数的单权重估计](../SlowSpectrum/README.zh.md) |
| 时变系数如何作用在整个输入空间上？ | [保留时间矩的线性乘法](../LinearMultipliers/README.zh.md) |
| 如何恢复低频约化解的五组数据？ | [低频约化解的重建](../LowCoordinates/README.zh.md) |
| 如何处理随时间移动的奇性？ | [高度方程的固定分母](../DrivenResponse/README.zh.md) |
| 反演后第一行方程是否精确成立？ | [高度的时空导数](../HeightEquation/README.zh.md) |
| 质量和通量各带来多大误差？ | [低频余项的衰减](../SmallRemainders/README.zh.md) |
| 如何把冻结的守恒律带回真实厚度？ | [参考质量与通量](../ReferenceBalance/README.zh.md) |
| 怎样避免反复求导时变的均值分母？ | [固定均值修正](../MeanCorrection/README.zh.md) |
| 修正守恒律后哪些输入会发生变化？ | [真实质量平衡](../MovingBalance/README.zh.md) |
| 三个方程能否同时落在原来的输入空间？ | [低频误差算子](../LowErrorMap/README.zh.md) |
| 十一项输出和误差能否同时受控？ | [低频近似右逆](../LowSolutionOperator/README.zh.md) |
| 怎样消去高低频全部误差？ | [时变方程的精确右逆](../ExactRightInverse/README.zh.md) |
| 怎样保证解的所有分量均为实值？ | [实值右逆](../RealRightInverse/README.zh.md) |
## 第 4 节的慢质量输入与非线性修正

| 问题 | Lean 证明 |
| --- | --- |
| 怎样避免在转弯处将固定质量除以很小的宽度？ | [慢质量输入的直接构造](../ShiftedMass/README.zh.md) |
| 能否只用移位时间导数控制整个解？ | [纯质量输入的精确求解](../PureMassInverse/README.zh.md) |
| 文稿中的实际厚度和慢质量能否同时使用？ | [热斜率平方的固定解](../SquarePreparation/README.zh.md) |
| 哪两个估计足以得到不动点和原方程？ | [正则修正的闭球定理](../CorrectionBall/README.zh.md) |
| 非线性公式只在闭球上有界时怎样使用右逆？ | [实值场的乘积与五分量编码](../RealFields/README.zh.md) |
| 怎样直接估计正平方根、倒数及其变化？ | [平方根与倒数](../RealCalculus/README.zh.md) |
| 怎样保住倒数中的精确厚度尺度？ | [移动几何权重](../MovingWeights/README.zh.md) |
| 怎样分别核对非线性项的大小与 Lipschitz 常数？ | [闭球上的值与差分估计](../BallCalculus/README.zh.md) |
| 怎样去掉质量变化中的时间指数分母？ | [相对质量与正性](../RelativeMass/README.zh.md) |
| 高度、通量、质量怎样同时达到闭球定理的两个门槛？ | [五个右端项的统一界](../FiveLoads/README.zh.md) |
| 能否为五个显式输入获得同一个实值解？ | [非线性修正方程的条件解](../NonlinearSolver/README.zh.md) |
| 分量重组后是否确实等于原稿的三个非线性表达式？ | [三个物理右端的重组](../PhysicalLoads/README.zh.md) |
| 实值解怎样恢复原方程和切换误差？ | [闭半轴上的嵌入图](../PhysicalChart/README.zh.md) |

## 第 4 节的实际背景构造

| 问题 | Lean 证明 |
| --- | --- |
| 哪些实际输入已经满足全时间 Fourier 估计？ | [快脉冲和共同截断](../PulseExtension/README.zh.md) |
| 偶频热解怎样满足转点和脉冲区两种估计？ | [偶频热解的整体与局部界](../EvenProfiles/README.zh.md) |
| 怎样处理奇频热解中不衰减的项？ | [奇频热解与第一谐波](../OddProfiles/README.zh.md) |
| 给定脉冲区间，能否直接构造满足终点公式的嵌入图？ | [非线性嵌入图与终点公式](../ActualChart/README.zh.md) |

## 同一图解的正则性

| 问题 | Lean 证明 |
| --- | --- |
| 固定一个解，哪些时间导数与角度联合连续？ | [修正解的时间导数与联合连续性](../TemporalJets/README.zh.md) |
| 能否把切换时刻移到开半轴内部？ | [实际图解的切换区间](../InteriorWindow/README.zh.md) |
| 真实图方程的各分量能否在同一条解上对时间求导？ | [实际物理场的两阶时间导数](../InitialRegularity/README.zh.md) |
| 不预设无穷光滑性，物质周期是否已经守恒？ | [有限阶图解的质量守恒](../FiniteConservation/README.zh.md) |
| 怎样让空间微分算子的系数只依赖时间？ | [归一化度量角与输运公式](../MetricAngle/README.zh.md) |
| 怎样在整圈上处理切向量的方向变化？ | [复切向量的导数商守恒式](../StressQuotient/README.zh.md) |
| 怎样消去方程中随空间变化的最高阶系数？ | [两种时间方向的热方程](../ConjugateEquation/README.zh.md) |
| 两个时间方向怎样给出同一个解的正则性？ | [共轭热方程的一阶增益](../HeatGain/README.zh.md) |
| 非线性项会不会抵消一阶增益？ | [所有角向导数](../AngularRegularity/README.zh.md) |
| 方程中只依赖时间的未知量怎样确定？ | [转折点和周期平均](../TurnAndMean/README.zh.md) |
| 怎样避免每提高一阶就重新选解？ | [度量角下的时空光滑性](../SmoothAngle/README.zh.md) |
| 怎样在移动零点处约去一个平方因子？ | [有时间参数的光滑除法](../TransverseDivision/README.zh.md) |
| 转折点处的高度和应变也光滑吗？ | [恢复原坐标的联合光滑性](../OriginalRegularity/README.zh.md) |
| 能否在满足终点误差界的同一切片上接续普通弹性流？ | [收缩相位和接续普通流](../ActualReference/README.zh.md) |

</details>

<details open>
<summary>相对高度、端部曲率与最低高度（第 7 节）</summary>

## 普通流的相对高度估计

| 问题 | Lean 证明 |
| --- | --- |
| 必须先把闭曲线分成两张图才能比较吗？ | [沿曲线的相对高度方程](../IntrinsicError/README.zh.md) |
| 能否保留曲率偏差前的一次幂？ | [相对高度的逐点误差界](../DefectScale/README.zh.md) |
| 曲率较大时，怎样吸收二阶导数的正项？ | [相对高度和斜率的局部能量界](../HeightCoercivity/README.zh.md) |
| 曲线上的变系数需要逐点一致有界吗？ | [闭曲线整圈的相对高度界](../ClosedHeight/README.zh.md) |
| 怎样消去切向速度，并容许时间系数出现峰值？ | [相对高度的时间估计](../TransportedHeight/README.zh.md) |
| 固定相位和比例后，图像还满足原方程吗？ | [固定观察点的精确参照图像](../FrozenGraph/README.zh.md) |
| 实际曲线出现竖直切线或折返时，怎样比较高度？ | [闭浸入曲线与图像的直接比较](../ImmersedComparison/README.zh.md) |
| 局部权重的导数与法向速度怎样估计？ | [局部截断和法向力的代价](../LocalHeightWeight/README.zh.md) |
| 初始的精细斜率估计要一直保持吗？ | [初值、边缘和末时刻的误差](../LocalExpense/README.zh.md) |
| 只给定初始误差和局部积分，可以直接控制后来曲线上的任意一点吗？ | [从初始局部误差控制末时刻高度](../DiskComparison/README.zh.md) |
| 怎样把原稿的角参数换成比较定理需要的弧长参数？ | [普通自由流的弧长坐标](../ArcCoordinates/README.zh.md) |
| 怎样把整圈越过直线的问题化为初始曲线上的估计？ | [原角参数下的整圈分离判据](../InitialCriteria/README.zh.md) |

## 初始曲线上的局部估计

| 问题 | Lean 证明 |
| --- | --- |
| 怎样同时估计任意观察点的弯曲能量和局部长度？ | [从两个有界原函数估计加权积分](../WeightedIntegrals/README.zh.md) |
| 如何同时估计两个转向点附近的曲率？ | [初始曲率](../TipGeometry/README.zh.md) |
| 怎样在原稿的观察时间上控制转向点附近的抬升项？ | [时间与抬升](../InitialScales/README.zh.md) |
| 匹配得到的曲线是否满足两个加权积分界？ | [实际初值](../InitialOutline/README.zh.md) |
| 如何从实际初始曲线得到整圈越线和任意间隔？ | [自由流主定理](../EmbeddedMigration/README.zh.md) |
| 能否同时指定初始长度和转数？ | [指定转数的自由迁移](../FreeMigration/README.zh.md) |
| 哪些解达到二次能量增长？ | [迁移解的初始能量](../EnergySequence/README.zh.md) |
| 固定长度与方向后，能量和间隔能否同时任意大？ | [固定长度下的能量](../PrescribedEnergy/README.zh.md) |
| 振荡后转数为何仍是正一，能保证多久无自交？ | [自然方向和嵌入时间](../NaturalFamily/README.zh.md) |
| 整条曲线最低点的三阶系数能否达到？ | [最低高度的精确首项](../ExactMinimum/README.zh.md) |

</details>

<details>
<summary>初始无自交、能量与几何变换（第 13 节）</summary>

## 由微观估计到闭曲线几何

| 第 13 节已核验的结论 | 使用的假设 |
| --- | --- |
| [整个相位区间无自交](../PhaseEmbedding/README.zh.md) | 简单正则的相位曲线族，微观曲线的位置误差有界，切向量误差充分小。 |
| [初始长度极限与能量二次增长](../InitialScaling/README.zh.md) | 快速振荡速度和二阶导数的一致逼近，慢曲线速度连续且处处非零。 |
| [超过初始长度任意倍的判据](../GapTransfer/README.zh.md) | 初始侧有位置和一阶导数估计，终止侧只需单向的距离估计。分隔线可以固定。 |
| [光滑重启与精确极限](../SmoothRestart/README.zh.md) | 正则曲线族在闭时间带上联合二次连续可微，正时间切片光滑。允许各频率独立选取重启时刻。 |
| [自由流可指定初始长度](../FreeScaling/README.zh.md) | 给定一个有严格分隔线的自由流，按四次时间缩放保留方程和迁移倍数。 |
| [简单闭曲线的切线转数](../Turning/README.zh.md) | 任意初始正则、无自交的闭曲线。只需一阶连续可微。 |
| [任意非零转数与指定长度](../SignedCover/README.zh.md) | 转数为 $n$ 时，输入为间隔倍数达到 $B\lvert n\rvert$ 的嵌入自由流例子。 |

</details>

<details>
<summary>三阶恒等式与最优分配（第 6 节）</summary>

## 为什么会保留一半

把第一段辅助运动和第二段普通松弛的平均高度变化按波形振幅展开，记三阶系数为 $P_3,Q_3$。在周期性、衰减和光滑性条件下，

$$P_3=-2Q_3,\qquad P_3+Q_3=P_3/2.$$

推导只要两个空间恒等式。令 $u$ 同时按热方程和四阶热方程演化，令 $v$ 为密度的二阶修正。尖括号表示一个周期的平均。

$$
J(t,s)=\langle u(t,s)^3\rangle,\qquad A(t)=\langle v(t)u(t,0)\rangle,
\qquad A'=J(t,0),\qquad J_{tt}=-2J_s.
$$

于是 $Q(t)=-\frac12\int_0^\infty J(t,s)\,ds$ 满足 $Q''=-A'$。无穷远的衰减给出 $A=-Q'$。对时间积分就得到公式。第 23 至 25 页给出了证明。

对 $a\cos(kx+\alpha)+b\cos(2kx+\beta)$，精确公式是 $Q_3=k^2a^2b\cos(2\alpha-\beta)/12$。取 $\cos x-\cos 2x$，得到 $P_3=1/6$，$Q_3=-1/12$，最后留下 $1/12$。这些是三阶系数，有限振幅还有高阶余项。

任意有限个频率都可以分别指定相位。只有满足 $k_i+k_j=k_l$ 的三项才可能有贡献。固定频率和振幅绝对值，让所有波峰对齐可以使 $|Q_3|$ 达到最大。若各处变化的强弱用连续函数 $w$ 表示，取平均为零的高度调整 $g=P_3(\langle w\rangle-w)/2$，使最后各处的三阶系数都等于 $-Q_3\langle w\rangle$。任何调整后的最小值都不能超过平均值，等号要求处处相等。这就是唯一最优的连续分配。

## Lean 证明怎样分工

| 结果 | 文件 |
| --- | --- |
| 空间平均与分部积分 | [Average](../../Migration/Drift/Average.lean) |
| 无穷区间求导、端点和整体平衡 | [Integration](../../Migration/Drift/Integration.lean) |
| 从微分方程推出二比一恒等式 | [Law](../../Migration/Drift/Law.lean) |
| 构造任意有限波形的全部线性演化和二阶密度修正 | [Modes](../../Migration/Drift/Modes.lean) · [Profile](../../Migration/Drift/Profile.lean) |
| 频率筛选、时间积分、最优相位与具体系数 | [Resonance](../../Migration/Drift/Resonance.lean) · [Spectrum](../../Migration/Drift/Spectrum.lean) |
| 唯一最优分配及给定误差界后的正余量 | [Redistribution](../../Migration/Drift/Redistribution.lean) |

[三阶定理目录](../../Migration/Drift/Theorem.lean) · [三阶部分的构建步骤](README.md) · [核验记录](verification.json)

三阶部分独立编译了 10 个模块，逐一检查 37 个主要结论的公理依赖，并对该命名空间的 403 项声明执行[公理审计](../../Migration/Drift/AxiomAudit.lean)。各阶段的核验记录分开保存。

</details>
