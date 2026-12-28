# 闭曲线自由弹性流的自相似解

本项目研究 [Miura 与 Wheeler 第 1.2 节](https://arxiv.org/abs/2404.12619) 的自相似分类问题。其他公开问题在[上一级目录](../README.md)分别核验。

解析参数化给出了必要充分条件。所有返回方程根的数目和分布尚未逐族确定。各篇研究稿的证明状态以对应说明与核验记录为准。

[分类与能量](#分类与能量) · [双扭线与低能解](#双扭线与低能解) · [高应力下的形状与周期](#高应力下的形状与周期) · [有界转角与应力间隙](#有界转角与应力间隙) · [镜面对称与解族](#镜面对称与解族) · [自交点与交角](#自交点与交角) · [高频近似与图像极限](#高频近似与图像极限)

## 分类与能量

| 读者关心的问题 | 研究说明 | Lean 入口 |
| --- | --- | --- |
| 如何给所有自相似解建立一一对应的参数分类 | [全局实解析返回方程](Research/Analytic/README.zh.md) | [总定理](SolitonClassification/ArcConclusion.lean) |
| 哪些正旋转参数可由非圆闭曲线实现 | [指定区间、稠密性和双侧聚点](Research/PitchDensity/README.zh.md) | [具体证书与总定理](PitchLinuxFollowup/Branch/ConcreteDensity.lean) |
| 在这个分支上限制能量与长度之积后还有多少旋转参数 | [任意闭合周期与分母下界](Research/BranchCost/README.zh.md) | [固定上限下的有限性](PitchLinuxFollowup/Branch/ConcreteCost.lean) |
| 无理转角时这条分支的像怎样分布 | [无理转角的闭圆环与证书回放](Research/BranchAnnulus/README.zh.md) | [轨道闭包](PitchLinuxFollowup/Branch/ConcreteAnnulus.lean) |
| 允许所有闭合曲线时旋转参数谱有何结构 | [固定能量上界下的谱](Research/PitchSpectrum/README.zh.md) | [有限闭区间和解析曲线族](SolitonClassification/PitchSet/PitchSpectrum.lean) |
| 旋转参数趋于零时，能否在同一个非圆极限点构造解析弧 | [间隙、最小值与子列](Research/PitchAttainment/README.zh.md) · [端点解析弧](Research/ZeroPitchArc/README.zh.md) | [非圆极限](SolitonClassification/PitchSet/PitchLimit.lean) · [同一极限点的解析弧](SolitonClassification/PitchSet/ZeroPitchArc.lean) |
| 闭合解能否用互不重复、可以自由取值的实数坐标表示 | [解析族与可数例外](Research/Families/README.zh.md) | [参数分类和变形](SolitonClassification/Families/Theorem.lean) |
| 给定长度上界，需要多少个解析参数块 | [有限分块定理](Research/Preparation/README.zh.md) | [三种有限分类](SolitonClassification/Preparation/Theorem.lean) |
| 指定能量后还剩多少个自由参数 | [三个参数的上界](Research/Moduli/README.zh.md) | [能量谱与分类](SolitonClassification/Moduli/Theorem.lean) |
| 闭合自相似解的前两个能级是什么 | [一重圆与双扭线](Research/Minimum/README.zh.md) | [能量集合、等号条件和显式构造](SolitonClassification/Minimum/Theorem.lean) |
| 双扭线之上是否有严格能隙 | [第三能级确实存在](Research/Third/README.zh.md) | [能隙与遍历次数](SolitonClassification/Third/Theorem.lean) |
| 能量较低时有哪些形状 | [最低能量非圆解研究稿](Research/BernoulliComparison/LeastNoncircle.md) | [精确最小值与等号条件已在后续工作中形式化](SolitonClassification/Minimum/Theorem.lean) |
| 哪些带拐点的候选也可以排除 | [单侧曲率判据](Research/Threshold/README.zh.md) | [几何定理](SolitonClassification/Threshold/Curves.lean) |
| 怎样由有限个点确定整张图形 | [交点与采样](Research/Contact/README.zh.md) | [交点定理](SolitonClassification/Contact/Theorem.lean) |

## 双扭线与低能解

| 读者关心的问题 | 研究说明 | Lean 入口 |
| --- | --- | --- |
| 只看图形能否认出双扭线 | [位置的单向距离](Research/ImageRigidity/README.zh.md) | [图形孤立性](SolitonClassification/ImageRigidity/Theorem.lean) |
| 双扭线附近有哪些解，走几段才闭合 | [一个正积分与局部分类](Research/HillReturn/README.zh.md) | [完整局部定理](SolitonClassification/HillReturn/Theorem.lean) |
| 零总转角、归一化弯曲能至多为 $36\pi$ 时有哪些解 | [两个拐点与刚性](Research/Turning/README.zh.md) | [不需要曲率符号假设的分类](SolitonClassification/Turning/Theorem.lean) |
| 两段转向能否识别双扭线，允许平移和旋转 | [两段曲率判据](Research/Paired/README.zh.md) | [刚性与能量间隙](SolitonClassification/Paired/Theorem.lean) |
| 一次过中心的拐点能否识别整条双扭线 | [端点判别](Research/Endpoint/README.zh.md) | [单覆盖定理](SolitonClassification/Endpoint/Theorem.lean) |

## 高应力下的形状与周期

| 读者关心的问题 | 研究说明 | Lean 入口 |
| --- | --- | --- |
| 固定绕数与互素的大拐点半数，指定高应力范围内有多少种镜面对称形状 | [恰好三种](Research/ThreeShapes/README.zh.md) | [相似类计数](SolitonClassification/Mirror/ThreeShapes.lean) · [三个代表与穷尽性](SolitonClassification/Mirror/MirrorClassification.lean) |
| 三种形状的图像怎样趋近极限 | [整圈极限](Research/WholeOutline/README.zh.md) | [一致收敛与分类](SolitonClassification/Cycles/GeometricLimits.lean) |
| 高应力下的拐点计数与旋转群是否依赖镜面对称 | [最短周期与互素性](Research/PrimitivePeriods/README.zh.md) | [无对称假设的周期定理](SolitonClassification/Cycles/PrimitivePeriods.lean) · [统一计数](SolitonClassification/Cycles/ShapeNumber.lean) |
| 高应力下最小应力比能否识别双拐点支撑周期 | [严格阈值与轴比选择](Research/AxisChoice/README.zh.md) | [闭曲线判据](SolitonClassification/Limits/ClosedAxes.lean) |
| 应力或最远距离趋于无穷时还能保持旋转吗 | [相对旋转率衰减](Research/Decay/README.zh.md) | [定量估计与极限](SolitonClassification/Decay/Theorem.lean) |
| 有界转角的下界能否达到 | [达到最低值和任意内点应力比](Research/AllRatios/README.zh.md) | [全序列构造](SolitonClassification/Reflection/SharpDeparture.lean) |
| 如何从转角和拐点数反推最小应力比 | [估计与等号条件](Research/BoundedAngle/README.zh.md) | [有界转角定理](SolitonClassification/Limits/BoundedAngleLaw.lean) |
| 应力始终不低于峰值的固定正比例时，旋转率能有多大 | [与周期长度无关的指数衰减](Research/PitchLimit/README.zh.md) | [周期支撑](SolitonClassification/Limits/FreeScalePitch.lean) · [平面闭曲线](SolitonClassification/Limits/GeometricExponential.lean) |
| 最远距离和最大曲率如何相互控制 | [三个最大值的比较](Research/Radius/README.zh.md) | [三个最大值](SolitonClassification/Radius/Theorem.lean) |
| 旋转率与膨胀率之比能任意大吗 | [全局比值上界](Research/Pitch/README.zh.md) | [平面闭曲线定理](SolitonClassification/Pitch/Theorem.lean) |

## 有界转角与应力间隙

| 读者关心的问题 | 研究说明 | Lean 入口 |
| --- | --- | --- |
| 转角有界时，最小应力能有多小 | [应力间隙主定理](Research/StressGapLaw/README.zh.md) | [原曲线](SolitonClassification/Gap/ClosedStressGap.lean) · [归一化支撑](SolitonClassification/Gap/StressThreshold.lean) |
| 最近半周偏差的系数和方向 | [公式（3）](Research/AngleGap/README.zh.md) | [序列极限](SolitonClassification/Gap/AngleGapLaw.lean) · [统一估计](SolitonClassification/Gap/UniformHalfTurn.lean) |
| 零转角时的最小应力 | [三次方上界](Research/ZeroTurnBound/README.zh.md) | [一般周期支撑](SolitonClassification/Gap/InvariantMinimum.lean) · [原曲线](SolitonClassification/Gap/ZeroTurnStress.lean) |
| 实际复能量的归一化漂移 | [余项与尺度](Research/MeasuredDrift/README.zh.md) | [实乘子](SolitonClassification/Gap/BoundedMultiplier.lean) · [投影后的导数](SolitonClassification/Gap/MeasuredDefect.lean) |
| 校正复能量的完整公式 | [三次校正与周期返回](Research/ThirdHarmonicLaw/README.zh.md) | [任意次数的规则](SolitonClassification/Gap/SlowTransport.lean) · [统一定理](SolitonClassification/Gap/UniformRemainder.lean) |
| 旋转项怎样影响二阶能量 | [精确消项](Research/RotatingForce/README.zh.md) | [导数公式](SolitonClassification/Gap/DrivenEnergy.lean) · [旋转误差](SolitonClassification/Gap/PitchRemainder.lean) |
| 低应力区的极限方程 | [角参数下的极限圆](Research/AngularDriftLaw/README.zh.md) | [整周期一致估计](SolitonClassification/Gap/UniformDrift.lean) · [漂移余项](SolitonClassification/Gap/ObservedFlux.lean) |
| 转角有界时的两个极限 | [整周期变化与应力极值](Research/MomentVariation/README.zh.md) | [能量](SolitonClassification/Gap/RawMass.lean) · [冲量](SolitonClassification/Gap/RawImpulse.lean) |
| 校正后的法向分量会不会变号 | [周期最大值法](Research/SignedRatioLaw/README.zh.md) | [全周期定向](SolitonClassification/Gap/NoSignChange.lean) |
| 应力退化时的漂移 | [圆周恒等式](Research/CircleReduction/README.zh.md) | [归一化极限](SolitonClassification/Gap/FluxLimit.lean) · [校正微分方程](Research/DrivenFlow/README.zh.md) · [误差表](Research/UniformErrors/README.zh.md) |

## 镜面对称与解族

| 读者关心的问题 | 研究说明 | Lean 入口 |
| --- | --- | --- |
| 每个充分大的 $j$ 是否都有转数一、恰有 $4j$ 个简单拐点的嵌入纯膨胀子 | [最小周期与嵌入性](Research/FirstReturn/README.zh.md) | [存在定理](SolitonClassification/Reflection/SelectedEmbedding.lean) |
| 两个长周期图像能否穷尽镜面对称解中的长周期类 | [标记配对](Research/LongExhaustion/README.zh.md) | [穷尽性](SolitonClassification/Mirror/LongExhaustion.lean) |
| 任取的镜面点会趋近哪里 | [两种主轴极限](Research/ParameterLimits/README.zh.md) | [联合子列收敛](SolitonClassification/Mirror/ParameterLimits.lean) |
| 如何选取统一射击区间 | [半个几何周期](Research/GeometricHalf/README.zh.md) · [实测曲线到射击方程](Research/PhysicalFlight/README.zh.md) | [恢复定理](SolitonClassification/Mirror/PhysicalFlight.lean) |
| 自交会不会产生额外的图像对称 | [图像对称与旋转群](Research/RotationGroup/README.zh.md) | [旋转群阶数](SolitonClassification/Mirror/RotationOrder.lean) |
| 如何从曲率判断镜面对称 | [相似系数与镜面判据](Research/IntrinsicGenerator/README.zh.md) | [法线条件的充要性](SolitonClassification/Mirror/NormalCriterion.lean) |
| 两类标记是否可能给出同一图像 | [非相似性](Research/SeparateMarks/README.zh.md) | [两个不同形状](SolitonClassification/Mirror/TwoMarkedShapes.lean) |
| 怎样排除更短的支撑周期 | [周期和标记](Research/SupportMarks/README.zh.md) | [最小周期与两个标记](SolitonClassification/Mirror/MarkedGenerators.lean) |
| 四种标记闭合后会不会多重覆盖 | [最短闭合与拐点](Research/SignedClosures/README.zh.md) · [标记处的应力](Research/MarkedStress/README.zh.md) | [全部互素计数](SolitonClassification/Mirror/FourClosures.lean) |
| 两种方向和两类轴端如何选根 | [四种镜面标记](Research/MirrorAxes/README.zh.md) | [存在和局部唯一性](SolitonClassification/Mirror/MarkedSelection.lean) |
| 反射族中同一转角对应几个参数 | [精确根数和唯一极小点](Research/FiniteAngles/README.zh.md) | [有限振荡次数的计数公式](SolitonClassification/Reflection/PhysicalMultiplicity.lean) |
| 不同轴比处的反射解如何衔接 | [统一选根与各阶导数](Research/CompactBranch/README.zh.md) | [紧区间主定理](SolitonClassification/Reflection/CompactInterval.lean) |
| 如何精确达到下一个反射截面 | [第一个端点方程](Research/FirstShooting/README.zh.md) | [位置和积分的极限](SolitonClassification/Reflection/GraphConvergence.lean) |
| 转数和拐点数能否决定形状 | [图像不等价与有限交集](Research/DistinctImages/README.zh.md) | [同计数双支](SolitonClassification/Reflection/DistinctTwins.lean) |

## 自交点与交角

| 读者关心的问题 | 研究说明 | Lean 入口 |
| --- | --- | --- |
| [横截双点恰有 $M(N-1)$ 个](Research/CollisionCount/README.zh.md) | [由拐点数直接计数](SolitonClassification/Counting/InflectionsToPoints.lean) | [存在性与最短周期](SolitonClassification/Counting/CrossingTheorem.lean) |
| [小交角奇偶律](Research/NarrowCount/README.zh.md) | [统一门槛与小交角数](SolitonClassification/Counting/AngleTheorem.lean) | [双边估计](SolitonClassification/Counting/GeometricAngles.lean) |
| 交角的两个极限 | [相反相位的首项常数与普通相位的极限](Research/AngleLaw/README.zh.md) | [每个返回区间](SolitonClassification/Counting/VisitAngle.lean) |
| 全局计数 | [相位偏移有界](Research/LongOffsets/README.zh.md) · [按圈分区](Research/StripLimits/README.zh.md) | [定位定理](SolitonClassification/Counting/FiniteOffsets.lean) · [所有半波](Research/UniformGrid/README.zh.md) |
| 自交计数 | [极限交点](Research/CellGeometry/README.zh.md) · [局部稳定性](Research/GraphCrossing/README.zh.md) | [逐半波分类](SolitonClassification/Sheets/CellSolutions.lean) · [普通相位差](Research/ArcConvergence/README.zh.md) · [相反相位](Research/OppositeCrossing/README.zh.md) · [原曲线交点](Research/EachReturn/README.zh.md) |
| 比较不同圈的相对位移 | [分数波位移](Research/FractionalStep/README.zh.md) · [中点公式](Research/HalfWave/README.zh.md) | [一阶公式](SolitonClassification/Cycles/FractionalEndpoint.lean) · [二阶公式](SolitonClassification/Cycles/HalfAcceleration.lean) · [局部抵消](Research/TwoLaunches/README.zh.md) |
| 如何保留应力方向 | [含角度的返回映射](Research/LiftedReturn/README.zh.md) · [取样与横截性](Research/CurveSamples/README.zh.md) | [圆形与椭圆形的统一证明](SolitonClassification/Sheets/LiftedShear.lean) |
| 半个几何周期两端相距多远 | [相反相位](Research/OppositeWaves/README.zh.md) · [半波平均量](Research/HalfAverages/README.zh.md) | [实际取样的二阶比较](SolitonClassification/Sheets/ArbitraryStart.lean) · [纵向分离系数](Research/SignedSeparation/README.zh.md) |

## 高频近似与图像极限

| 读者关心的问题 | 研究说明 | Lean 入口 |
| --- | --- | --- |
| 沿同一直径往返的构造 | [转数为一时达到最小渐近拐点比](Research/DiameterTheorem/README.zh.md) · [构造步骤](Research/DiameterLimit/README.zh.md) | [闭合解序列](SolitonClassification/Ray/SharpSequence.lean) · [最小值定理](SolitonClassification/Ray/InflectionMinimum.lean) |
| 转数为零的旋转膨胀解能否实现每个充分大的偶数拐点数 | [构造步骤](Research/RotatingFamily/README.zh.md) | [两个方向的演化与渐近公式](SolitonClassification/Spiral/RotatingExpanders.lean) |
| 长度接近下界时，怎样识别直径两端的行为 | [证明步骤](Research/LengthExcess/README.zh.md) | [旋转系数与横向偏移的极限](SolitonClassification/Excess/PitchQuantization.lean) |
| 闭合周期的长度超过首项下界多少 | [对数下界和达到条件](Research/AttainmentCriterion/README.zh.md) | [一致估计](SolitonClassification/Excess/LogarithmicLower.lean) · [最优系数及其实现](SolitonClassification/Excess/SharpLength.lean) · [最短周期判据](SolitonClassification/Excess/PrimitiveWindow.lean) |
| 长度绝对误差趋零时，转数怎样决定旋转系数 | [转数与端点符号](Research/WindingLaw/README.zh.md) | [转数公式](SolitonClassification/Excess/WindingLaw.lean) · [实转角](SolitonClassification/Excess/AngleSectors.lean) |
| 哪些曲线达到近最短长度 | [按振荡段零点数分类](Research/NearMinimum/README.zh.md) | [奇偶两族总定理](SolitonClassification/NearMinimum/NearMinimumClassification.lean) · [研究稿](Research/HighStress/NearMinimumClassification.md) |
| 走完整个周期后看到什么 | [椭圆周线与闭圆环](Research/WholeImages/README.zh.md) | [两族曲线的 Hausdorff 极限](SolitonClassification/Reflection/ImageLimits.lean) |
| 弧长换参后是否仍收敛 | [位置收敛与导数间隙](Research/ArcEllipse/README.zh.md) | [两种闭合解的完整结论](SolitonClassification/Reflection/PhysicalEllipse.lean) |
| 在多长的区间上接近椭圆 | [位置的显式极限](Research/EllipseImage/README.zh.md) | [随振荡数增长的区间](SolitonClassification/Reflection/Subquadratic.lean) |
| 高频振荡时能否同时控制参数导数 | [光滑平均](Research/SmoothAveraging/README.zh.md) | [存在](SolitonClassification/Reflection/SmoothAveraging.lean) · [一致收敛](SolitonClassification/Reflection/CompactFamilies.lean) |
