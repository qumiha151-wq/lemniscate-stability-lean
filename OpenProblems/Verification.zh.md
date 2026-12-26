# Lean 核验范围

[返回六个问题](README.md) · [专题与论文稿](Topics.zh.md)

下表列出可以直接检查的结论。研究稿有时讨论更强的命题，核验范围以链接中的定理陈述为准。表中存在性定理允许各自选取不同的初始曲线。

## 主要定理和复算记录

| 主题 | 从哪里查看定理 | 复核材料 |
| --- | --- | --- |
| 双扭线 | [原有稳定性证明](../Lemniscate.lean) · [多重覆盖谱隙](LemniscateSpectrum/LemniscateSpectrum/Theorem.lean) | [谱隙说明](LemniscateSpectrum/README.zh.md) · [核验记录](LemniscateSpectrum/verification.json) |
| 自相似解 | [有向遍历](SolitonClassification/SolitonClassification/ArcAnswer.lean) · [图像](SolitonClassification/SolitonClassification/ArcConclusion.lean) · [解析参数](SolitonClassification/SolitonClassification/Moduli/Theorem.lean) | [解析分类](SolitonClassification/Research/Moduli/verification.json) · [能隙](SolitonClassification/Research/Third/verification.json) |
| 任意转数的长度、能量和圆周分布 | [证明](LengthGrowth/Research/AllTurnLimits/README.zh.md) · [联合定理](LengthGrowth/LengthGrowth/TwoEnds/AllTurnLimits.lean) | [核验记录](LengthGrowth/Research/AllTurnLimits/verification.json) |
| 任意转数的中心极限与位置误差 | [证明](LengthGrowth/Research/ArcDisk/README.zh.md) · [定理](LengthGrowth/LengthGrowth/TwoEnds/UniformTracking.lean) | [核验记录](LengthGrowth/Research/ArcDisk/verification.json) |
| 任意转数的端点力与高度极限 | [证明](LengthGrowth/Research/OuterHeight/README.zh.md) · [定理](LengthGrowth/LengthGrowth/TwoEnds/OuterHeight.lean) | [核验记录](LengthGrowth/Research/OuterHeight/verification.json) |
| 任意转数的弯曲能量和曲率峰值 | [证明](LengthGrowth/Research/AllTurnEnergy/README.zh.md) · [定理](LengthGrowth/LengthGrowth/TwoEnds/AllTurnEnergy.lean) | [核验记录](LengthGrowth/Research/AllTurnEnergy/verification.json) |
| 任意转数的六个简单拐点与增长率 | [证明](LengthGrowth/Research/SixAllTurns/README.zh.md) · [定理](LengthGrowth/LengthGrowth/TwoEnds/SixAllTurns.lean) | [核验记录](LengthGrowth/Research/SixAllTurns/verification.json) |
| 任意转数的光滑纯法向流与长度反例 | [证明](LengthGrowth/Research/MaterialGrowth/README.zh.md) · [定理](LengthGrowth/LengthGrowth/TwoEnds/MaterialGrowth.lean) | [核验记录](LengthGrowth/Research/MaterialGrowth/verification.json) |
| 任意转数的闭曲线与共同长度增长率 | [证明](LengthGrowth/Research/DrivenGrowth/README.zh.md) · [定理](LengthGrowth/LengthGrowth/TwoEnds/DrivenGrowth.lean) | [核验记录](LengthGrowth/Research/DrivenGrowth/verification.json) |
| 原始匹配在实际演化中的保持 | [证明](LengthGrowth/Research/EvolutionAxis/README.zh.md) · [定理](LengthGrowth/LengthGrowth/TwoEnds/EvolutionAxis.lean) | [核验记录](LengthGrowth/Research/EvolutionAxis/verification.json) |
| 左端定向的重构与反射轴守恒 | [证明](LengthGrowth/Research/MovingAxis/README.zh.md) · [定理](LengthGrowth/LengthGrowth/TwoEnds/MovingAxis.lean) | [核验记录](LengthGrowth/Research/MovingAxis/verification.json) |
| 正时间逐点曲率方程 | [证明](LengthGrowth/Research/NeumannClassical/README.zh.md) · [定理](LengthGrowth/LengthGrowth/TwoEnds/NeumannClassical.lean) | [核验记录](LengthGrowth/Research/NeumannClassical/verification.json) |
| 两端同为 Neumann 条件的全部空间阶数 | [证明](LengthGrowth/Research/NeumannSmoothing/README.zh.md) · [定理](LengthGrowth/LengthGrowth/TwoEnds/NeumannSmoothing.lean) | [核验记录](LengthGrowth/Research/NeumannSmoothing/verification.json) |
| 固定区间上的长度与输运积分公式 | [证明](LengthGrowth/Research/FixedNeumann/README.zh.md) · [定理](LengthGrowth/LengthGrowth/TwoEnds/NeumannFlow.lean) | [核验记录](LengthGrowth/Research/FixedNeumann/verification.json) |
| 整段曲率的余弦系数方程 | [证明](LengthGrowth/Research/NeumannModes/README.zh.md) · [定理](LengthGrowth/LengthGrowth/TwoEnds/CosineSystem.lean) | [核验记录](LengthGrowth/Research/NeumannModes/verification.json) |
| 余弦读数在每个正时间的演化方程 | [证明](LengthGrowth/Research/CosineEvolution/README.zh.md) · [定理](LengthGrowth/LengthGrowth/TwoEnds/LowMoments.lean) | [核验记录](LengthGrowth/Research/CosineEvolution/verification.json) |
| 归一化区间与余弦权重的输运 | [证明](LengthGrowth/Research/CosineGrid/README.zh.md) · [定理](LengthGrowth/LengthGrowth/TwoEnds/GridMoments.lean) | [核验记录](LengthGrowth/Research/CosineGrid/verification.json) |
| 双端的弱时间导数与移动加权积分 | [证明](LengthGrowth/Research/ArmMoments/README.zh.md) · [定理](LengthGrowth/LengthGrowth/TwoEnds/ArmMomentRule.lean) | [核验记录](LengthGrowth/Research/ArmMoments/verification.json) |
| 双端四阶空间导数与中心匹配 | [证明](LengthGrowth/Research/ArmSections/README.zh.md) · [定理](LengthGrowth/LengthGrowth/TwoEnds/PairedSections.lean) | [核验记录](LengthGrowth/Research/ArmSections/verification.json) |
| 两臂的曲率演化与实际初始读数 | [证明](LengthGrowth/Research/MovingEvolution/README.zh.md) · [定理](LengthGrowth/LengthGrowth/TwoEnds/ReferenceEvolution.lean) | [核验记录](LengthGrowth/Research/MovingEvolution/verification.json) |
| 任意转数的双端非线性匹配，式 (7) | [证明](LengthGrowth/Research/EquationSeven/README.zh.md) · [定理](LengthGrowth/LengthGrowth/TwoEnds/EquationSeven.lean) | [核验记录](LengthGrowth/Research/EquationSeven/verification.json) |
| 零至四阶导数的加权乘积 | [证明](LengthGrowth/Research/WeightedProducts/README.zh.md) · [定理](LengthGrowth/LengthGrowth/TwoEnds/ProductLoad.lean) | [核验记录](LengthGrowth/Research/WeightedProducts/verification.json) |
| 曲率方程的五系数分解与差值估计 | [证明](LengthGrowth/Research/FiveCoefficients/README.zh.md) · [定理](LengthGrowth/LengthGrowth/TwoEnds/CurvatureIdentity.lean) | [核验记录](LengthGrowth/Research/FiveCoefficients/verification.json) |
| 式 (7) 的两端长度方程与初始闭合 | [证明](LengthGrowth/Research/NonlinearLengths/README.zh.md) · [定理](LengthGrowth/LengthGrowth/TwoEnds/LengthSystem.lean) | [核验记录](LengthGrowth/Research/NonlinearLengths/verification.json) |
| 原函数和坐标速度的时间衰减 | [证明](LengthGrowth/Research/PrimitiveBoundsTime/README.zh.md) · [定理](LengthGrowth/LengthGrowth/TwoEnds/SpeedDifference.lean) | [核验记录](LengthGrowth/Research/PrimitiveBoundsTime/verification.json) |
| 坐标变换与一致差值估计 | [证明](LengthGrowth/Research/CoordinateBounds/README.zh.md) · [定理](LengthGrowth/LengthGrowth/TwoEnds/InverseVariation.lean) | [核验记录](LengthGrowth/Research/CoordinateBounds/verification.json) |
| 移动坐标与原函数的非线性分解 | [证明](LengthGrowth/Research/PrimitiveSplit/README.zh.md) · [定理](LengthGrowth/LengthGrowth/TwoEnds/ArmFeedback.lean) | [核验记录](LengthGrowth/Research/PrimitiveSplit/verification.json) |
| 两臂的逐时连续代表和一致估计 | [证明](LengthGrowth/Research/EveryTime/README.zh.md) · [定理](LengthGrowth/LengthGrowth/TwoEnds/ArmBounds.lean) | [核验记录](LengthGrowth/Research/EveryTime/verification.json) |
| 双端曲率与长度的独立误差 | [证明](LengthGrowth/Research/StaticInputs/README.zh.md) · [定理](LengthGrowth/LengthGrowth/TwoEnds/LeadingSolution.lean) | [核验记录](LengthGrowth/Research/StaticInputs/verification.json) |
| 演化解族的非线性初始闭合 | [证明](LengthGrowth/Research/NonlinearReadings/README.zh.md) · [定理](LengthGrowth/LengthGrowth/TwoEnds/ClosedInputs.lean) | [核验记录](LengthGrowth/Research/NonlinearReadings/verification.json) |
| 含长度变化的受约束线性系统，式 (7) 左侧 | [证明](LengthGrowth/Research/LinearSystem/README.zh.md) · [定理](LengthGrowth/LengthGrowth/TwoEnds/EquationSevenLinear.lean) | [核验记录](LengthGrowth/Research/LinearSystem/verification.json) |
| 两端位移与积分算子的精确范数 | [证明](LengthGrowth/Research/EndDisplacement/README.zh.md) · [定理](LengthGrowth/LengthGrowth/TwoEnds/PositionSharp.lean) | [核验记录](LengthGrowth/Research/EndDisplacement/verification.json) |
| 两端速度的一阶变化与时间权重 | [证明](LengthGrowth/Research/EndpointVelocity/README.zh.md) · [定理](LengthGrowth/LengthGrowth/TwoEnds/GammaPair.lean) | [核验记录](LengthGrowth/Research/EndpointVelocity/verification.json) |
| 任意转数的受约束线性演化，式 (6) | [证明](LengthGrowth/Research/EquationSix/README.zh.md) · [定理](LengthGrowth/LengthGrowth/TwoEnds/EquationSix.lean) | [核验记录](LengthGrowth/Research/EquationSix/verification.json) |
| 带初始约束的双端参考方程 | [证明](LengthGrowth/Research/JointReference/README.zh.md) · [定理](LengthGrowth/LengthGrowth/TwoEnds/UniformReference.lean) | [核验记录](LengthGrowth/Research/JointReference/verification.json) |
| 右端校正的时间导数、方程与读数 | [证明](LengthGrowth/Research/ControlLaw/README.zh.md) · [定理](LengthGrowth/LengthGrowth/TwoEnds/PulseEstimate.lean) | [核验记录](LengthGrowth/Research/ControlLaw/verification.json) |
| 校正函数的空间导数与中心迹 | [证明](LengthGrowth/Research/ControlFields/README.zh.md) · [定理](LengthGrowth/LengthGrowth/TwoEnds/PulseIsolation.lean) | [核验记录](LengthGrowth/Research/ControlFields/verification.json) |
| 闭合读数与双侧受迫项 | [证明](LengthGrowth/Research/ClosureSystem/README.zh.md) · [定理](LengthGrowth/LengthGrowth/TwoEnds/UniformClosing.lean) | [核验记录](LengthGrowth/Research/ClosureSystem/verification.json) |
| 有符号闭合量的导数与余项 | [证明](LengthGrowth/Research/SignedReadings/README.zh.md) · [定理](LengthGrowth/LengthGrowth/TwoEnds/ClosureDerivative.lean) | [核验记录](LengthGrowth/Research/SignedReadings/verification.json) |
| 整段的两条截断估计 | [证明](LengthGrowth/Research/SignedComparison/README.zh.md) · [定理](LengthGrowth/LengthGrowth/TwoEnds/BothEstimates.lean) | [核验记录](LengthGrowth/Research/SignedComparison/verification.json) |
| 截断线性化的双端右逆 | [证明](LengthGrowth/Research/PhysicalInverse/README.zh.md) · [定理](LengthGrowth/LengthGrowth/TwoEnds/PairedSolution.lean) | [核验记录](LengthGrowth/Research/PhysicalInverse/verification.json) |
| 截断线性化的空间算子估计 | [证明](LengthGrowth/Research/OperatorEstimate/README.zh.md) · [定理](LengthGrowth/LengthGrowth/TwoEnds/IntervalOperator.lean) | [核验记录](LengthGrowth/Research/OperatorEstimate/verification.json) |
| 有符号区间上的残差与速度 | [证明](LengthGrowth/Research/SignedEstimate/README.zh.md) · [定理](LengthGrowth/LengthGrowth/TwoEnds/SignedResidual.lean) | [核验记录](LengthGrowth/Research/SignedEstimate/verification.json) |
| 双端参考右逆 | [证明](LengthGrowth/Research/PairedInverse/README.zh.md) · [定理](LengthGrowth/LengthGrowth/TwoEnds/ReferenceInverse.lean) | [核验记录](LengthGrowth/Research/PairedInverse/verification.json) |
| 拼接后的空间和时间正则性 | [证明](LengthGrowth/Research/ArmRegularity/README.zh.md) · [定理](LengthGrowth/LengthGrowth/TwoEnds/ArmRegular.lean) | [核验记录](LengthGrowth/Research/ArmRegularity/verification.json) |
| 不等长双端的联合校正 | [证明](LengthGrowth/Research/CoupledWindows/README.zh.md) · [定理](LengthGrowth/LengthGrowth/TwoEnds/JointCorrection.lean) | [核验记录](LengthGrowth/Research/CoupledWindows/verification.json) |
| 整线加权右逆 | [时间演化](LengthGrowth/Research/CentralEvolution/README.zh.md) · [定理](LengthGrowth/LengthGrowth/TwoEnds/CentralSolver.lean) | [核验记录](LengthGrowth/Research/CentralEvolution/verification.json) |
| 整线四阶算子和接缝条件 | [定义域](LengthGrowth/Research/WholeLineDomain/README.zh.md) · [定理](LengthGrowth/LengthGrowth/TwoEnds/SectorCoordinates.lean) | [核验记录](LengthGrowth/Research/WholeLineDomain/verification.json) |
| 具体剖面的奇偶解算子 | [方向导数](LengthGrowth/Research/CenteredVariation/README.zh.md) · [定理](LengthGrowth/LengthGrowth/TwoEnds/ProfileSolvers.lean) | [核验记录](LengthGrowth/Research/CenteredVariation/verification.json) |
| 双端线性算子的共同权重 | [证明](LengthGrowth/Research/EvenLines/README.zh.md) · [定理](LengthGrowth/LengthGrowth/TwoEnds/CommonWeight.lean) | [核验记录](LengthGrowth/Research/EvenLines/verification.json) |
| 任意转数的六拐点初始曲线 | [坐标定理](LengthGrowth/LengthGrowth/TwoEnds/EveryClass.lean) · [证明](LengthGrowth/Research/InitialLoops/README.zh.md) | [核验记录](LengthGrowth/Research/InitialLoops/verification.json) |
| 双端初始闭合 | [反射轴与误差](LengthGrowth/Research/CommonAxis/README.zh.md) · [精确修正](LengthGrowth/Research/ExactClosure/README.zh.md) · [定理](LengthGrowth/LengthGrowth/TwoEnds/SmallClosure.lean) | [误差](LengthGrowth/Research/CommonAxis/verification.json) · [修正](LengthGrowth/Research/ExactClosure/verification.json) |
| 双端扰动与反射后的零点 | [定理](LengthGrowth/LengthGrowth/Inflections/RobustThree.lean) · [证明](LengthGrowth/Research/TwoSides/README.zh.md) · [反射](LengthGrowth/Research/DoubleCount/README.zh.md) | [三点](LengthGrowth/Research/TwoSides/verification.json) · [六点](LengthGrowth/Research/DoubleCount/verification.json) |
| 六拐点流与弧长分布 | [联合定理](LengthGrowth/LengthGrowth/Inflections/SixPhysicalLimits.lean) · [证明](LengthGrowth/Research/AllTests/README.zh.md) | [核验记录](LengthGrowth/Research/AllTests/verification.json) |
| 六拐点流的三个极限 | [联合定理](LengthGrowth/LengthGrowth/Inflections/SixEnergy.lean) · [证明](LengthGrowth/Research/EnergyPeaks/README.zh.md) | [核验记录](LengthGrowth/Research/EnergyPeaks/verification.json) |
| 每时刻六个简单拐点 | [增长与计数](LengthGrowth/LengthGrowth/Inflections/SixInflections.lean) · [证明](LengthGrowth/Research/SixFlow/README.zh.md) | [核验记录](LengthGrowth/Research/SixFlow/verification.json) |
| 长度增长 | [旋转剖面](LengthGrowth/LengthGrowth/Barrier/Theorem.lean) · [光滑闭曲线解](LengthGrowth/LengthGrowth/ActualFlow/SmoothOutcome.lean) | [单区间估计](LengthGrowth/Research/Barrier/README.zh.md) · [核验记录](LengthGrowth/Research/Barrier/verification.json) |
| 质心逃逸的无穷族 | [系数与实际流](CentroidEscape/Research/Radial/RadialCentroid/CentroidTheorem.lean) · [解析证明](CentroidEscape/Research/Radial/README.zh.md) | [独立工程核验](CentroidEscape/Research/Radial/verification.json) |
| 质心逃逸的具体例子 | [两点估计](CentroidEscape/CentroidEscape/Intrinsic/TwoPoints.lean) · [实际解](CentroidEscape/CentroidEscape/Intrinsic/Solution.lean) | [两点法核验](CentroidEscape/Research/Intrinsic/verification.json) · [高精度证明](CentroidEscape/Research/Chords/README.zh.md) |
| 自由流迁移 | [逐段拼接](Migration/KernelReplay/Chain.lean) · [纯法向解和初值邻域](Migration/KernelReplay/Free.lean) | [复算步骤](Migration/KernelReplay/README.zh.md) · [核验记录](Migration/KernelReplay/verification.json) |
| 固定转数的频谱扰动 | [推导](PenalizedMigration/Research/WindingFlow/README.zh.md) · [定理](PenalizedMigration/PenalizedMigration/Carrier/WindingPerturbation.lean) | [核验记录](PenalizedMigration/Research/WindingFlow/verification.json) |
| 自由流与整段惩罚系数的等价性 | [推导](PenalizedMigration/Research/FreeToPenalty/README.zh.md) · [定理](PenalizedMigration/PenalizedMigration/Carrier/FreeEquivalence.lean) | [核验记录](PenalizedMigration/Research/FreeToPenalty/verification.json) |
| 整段系数的转数和长度 | [推导](PenalizedMigration/Research/PenalizedDegree/README.zh.md) · [定理](PenalizedMigration/PenalizedMigration/Carrier/UniformWinding.lean) | [核验记录](PenalizedMigration/Research/PenalizedDegree/verification.json) |
| 同一条运动的所有有向遍历 | [推导](PenalizedMigration/Research/CommonSwitch/README.zh.md) · [定理](PenalizedMigration/PenalizedMigration/Carrier/CommonSwitch.lean) | [核验记录](PenalizedMigration/Research/CommonSwitch/verification.json) |
| 初始无自交的惩罚流 | [统一缩放](PenalizedMigration/Research/UniformPenaltyScaling/README.zh.md) · [弧长积分与最低投影](PenalizedMigration/Research/WeakTerminal/README.zh.md) | [缩放核验](PenalizedMigration/Research/UniformPenaltyScaling/verification.json) · [弱收敛核验](PenalizedMigration/Research/WeakTerminal/verification.json) |
| 正惩罚迁移 | [任意正系数、统一缩放和初值邻域](PenalizedMigration/KernelReplay/Penalized.lean) | [独立复算入口](PenalizedMigration/KernelReplay/README.zh.md) · [共用轨道的记录](Migration/KernelReplay/verification.json) |

## 计算用在哪里

- 长度反例在一个区间上检查 13 个多项式残差。后续的全时间演化由解析估计控制。
- 质心逃逸的解析证明单独放在 `CentroidEscape/Research/Radial`。该工程引用分类工程的直径极限和质心工程的光滑流，两个原工程仍可独立核验。
- 质心的两点法在单个区间上核验闭合所需的多项式。独立的高精度构造采用 72 段，给出更窄的系数范围。
- 两个零转数迁移例子共用 454 段参考轨道。按[完整复算步骤](Migration/KernelReplay/README.zh.md)恢复固定输入并逐段核验。一般引理编译成功，只能说明这些引理成立。具体轨道还需要单独核验。[变系数配平方](Migration/Research/AdaptiveRate/README.zh.md)改进了误差上界，现有实例仍使用原网格。

## 研究稿中的加强结论

| 研究方向 | 已有结果 | 仍需区分的范围 |
| --- | --- | --- |
| 自相似分类 | [全局解析参数表](SolitonClassification/Research/Moduli/README.zh.md)与[交点数上界](SolitonClassification/Research/Contact/README.zh.md) | [带镜像的时间序列、有限分支与四维投影](SolitonClassification/Research/Extensions/README.zh.md)与[圆和双扭线的精确编号](SolitonClassification/Research/Examples/README.zh.md)均已核验。此外，能量不超过 $16\pi^2$ 时的[非零转数分类](SolitonClassification/Research/OneTurn/README.zh.md)也已核验。 |
| 高阶正则性 | [任意阶能量界与光滑收敛判据](LengthGrowth/Research/Smoothing/README.zh.md) | 对任意转数成立。判定极限形状仍需具体的低阶收敛证明。 |
| 非零转数的低能流 | [长度极限与收敛速率](LengthGrowth/OneTurn/OneTurnFlow/Asymptotic.lean) · [光滑圆形极限](LengthGrowth/OneTurn/OneTurnFlow/RoundTheorem.lean) · [独立核验](LengthGrowth/OneTurn/README.zh.md) | 从任一满足 $U\le16\pi^2$ 的时刻起成立。等号时允许二重圆。 |
| 两种极限形状 | [统一定理](LengthGrowth/Bernoulli/BernoulliFlow/TwoShapes.lean) · [证明与核验](LengthGrowth/Bernoulli/Orientation.zh.md) | 只需某一时刻 $U\le4\pi^2+74$。零转数下光滑收敛到固定双扭线，非零转数下光滑收敛到固定圆。两者都有精确长度系数。 |
| 惯性矩与长度 | [等价判据](LengthGrowth/Bernoulli/BernoulliFlow/MomentGrowth.lean) · [双扭线比较公式与核验](LengthGrowth/Bernoulli/README.zh.md) | 适用于任意转数。由局部比较不等式推出的是充分条件，尚未据此确定整个吸引域。 |
| 周期波、负特征函数与谱隙 | [完整表格](Migration/Research/Simple/WaveChecks.zh.md) · [负特征函数](Migration/Migration/Carrier/GroundState.lean) | [核验记录](Migration/Research/GroundMode/verification.json) |
| 角宽屏障与给定全时流的拉直 | [扰动曲线](Migration/Migration/Carrier/GroundEvolution.lean) · [演化定理](Migration/Migration/Carrier/FreeStraightening.lean) | [核验记录](Migration/Research/GraphLinearization/verification.json) |
| 相位区间的无自交判据 | [证明](Migration/Research/PhaseEmbedding/README.zh.md) · [定理](Migration/Migration/Carrier/StableEmbedding.lean) | [核验记录](Migration/Research/PhaseEmbedding/verification.json) |
| 宏观初始长度与弯曲能量 | [证明](Migration/Research/InitialScaling/README.zh.md) · [定理](Migration/Migration/Carrier/EnergyAsymptotic.lean) | [核验记录](Migration/Research/InitialScaling/verification.json) |
| 长度倍数与共同分隔线 | [证明](Migration/Research/GapTransfer/README.zh.md) · [定理](Migration/Migration/Carrier/HeightSeparation.lean) | [核验记录](Migration/Research/GapTransfer/verification.json) |
| 实际迁移解的能量 | [自由流极限](Migration/Research/EnergySequence/README.zh.md) · [指定长度与转数](Migration/Research/PrescribedEnergy/README.zh.md) · [有界惩罚区间](PenalizedMigration/Research/PenaltyEnergy/README.zh.md) | 对同一组迁移解证明二次能量增长。固定正惩罚系数时，允许的初始长度上限可随振荡次数变化。 |
| 整圈最低高度 | [双边估计](Migration/Research/ExactMinimum/README.zh.md) · [极限定理](Migration/Migration/Carrier/MinimumHeight/ExactMinimum.lean) · [复核](Migration/Research/ExactMinimum/verification.json) | 在普通演化的放大坐标中，最低高度除以振幅的三次方趋于 $m_0/12$。频率 $n$ 取充分大的偶数。 |
| 自然转数与初始嵌入时长 | [能量和时间](Migration/Research/NaturalFamily/README.zh.md) · [联合定理](Migration/Migration/Carrier/Orientation/NaturalFamily.lean) · [复核](Migration/Research/NaturalFamily/verification.json) | 固定 $n$ 后让微观周期数 $N$ 增大。实际解的转数为正一，保证嵌入的时长与 $N^{-2}$ 同阶，首次自交时刻没有确定。 |
| 光滑重启与精确极限 | [证明](Migration/Research/SmoothRestart/README.zh.md) · [定理](Migration/Migration/Carrier/SmoothSelection.lean) | [核验记录](Migration/Research/SmoothRestart/verification.json) |
| 自由流的缩放与指定长度 | [证明](Migration/Research/FreeScaling/README.zh.md) · [定理](Migration/Migration/Carrier/PrescribedLength.lean) | [核验记录](Migration/Research/FreeScaling/verification.json) |
| 简单闭曲线的切线转数 | [证明](Migration/Research/Turning/README.zh.md) · [定理](Migration/Migration/Carrier/TurningTheorem.lean) | [核验记录](Migration/Research/Turning/verification.json) |
| 任意非零转数与指定长度 | [证明](Migration/Research/SignedCover/README.zh.md) · [定理](Migration/Migration/Carrier/PrescribedTurn.lean) | [核验记录](Migration/Research/SignedCover/verification.json) |
| 调制波的法向力恒等式 | [证明](Migration/Research/ForceIdentity/README.zh.md) · [定理](Migration/Migration/Carrier/PointwiseDefect.lean) | [核验记录](Migration/Research/ForceIdentity/verification.json) |
| 显式向量修正与逐点二阶误差 | [证明](Migration/Research/FirstCorrection/README.zh.md) · [定理](Migration/Migration/Carrier/QuadraticDefect.lean) | [核验记录](Migration/Research/FirstCorrection/verification.json) |
| 长时间闭合近似解 | [证明](Migration/Research/LongApproximation/README.zh.md) · [定理](Migration/Migration/Carrier/LongApproximation.lean) | [核验记录](Migration/Research/LongApproximation/verification.json) |
| 完整线性算子的一致差值估计 | [证明](Migration/Research/OperatorEstimate/README.zh.md) · [定理](Migration/Migration/Carrier/OperatorEstimate.lean) | [核验记录](Migration/Research/OperatorEstimate/verification.json) |
| 平移扰动的完整导数 | [证明](Migration/Research/MovingHorizontal/README.zh.md) · [定理](Migration/Migration/Carrier/MovingHorizontal.lean) | [核验记录](Migration/Research/MovingHorizontal/verification.json) |
| 法向扰动的完整导数 | [证明](Migration/Research/MovingVertical/README.zh.md) · [定理](Migration/Migration/Carrier/MovingVertical.lean) | [核验记录](Migration/Research/MovingVertical/verification.json) |
| 原法向误差的完整线性化 | [证明](Migration/Research/PhysicalLinearization/README.zh.md) · [定理](Migration/Migration/Carrier/PhysicalLinearization.lean) | [核验记录](Migration/Research/PhysicalLinearization/verification.json) |
| 不用特征值计数的双向换基估计 | [证明](Migration/Research/TwoWay/README.zh.md) · [定理](Migration/Migration/Carrier/Frequency/TwoWay.lean) | [核验记录](Migration/Research/TwoWay/verification.json) |
| 雅可比算子的双向估计与谱隙 | [证明](Migration/Research/JacobiSystem/README.zh.md) · [定理](Migration/Migration/Carrier/Frequency/JacobiSystem.lean) | [核验记录](Migration/Research/JacobiSystem/verification.json) |
| 光滑雅可比特征基的存在与一致估计 | [证明](Migration/Research/CompleteJacobi/README.zh.md) · [定理](Migration/Migration/Carrier/Frequency/CompleteJacobi.lean) | [核验记录](Migration/Research/CompleteJacobi/verification.json) |
| 用紧参数区间统一估计时间核 | [证明](Migration/Research/Propagator/README.zh.md) · [定理](Migration/Migration/Carrier/Evolution/KernelDecay.lean) | [核验记录](Migration/Research/Propagator/verification.json) |
| 一般时间输入的共同解算子 | [证明](Migration/Research/CommonBounds/README.zh.md) · [定理](Migration/Migration/Carrier/Evolution/CommonBounds.lean) | [核验记录](Migration/Research/CommonBounds/verification.json) |
| 式 (10.8) 的共同线性右逆 | [证明](Migration/Research/FrozenInverse/README.zh.md) · [定理](Migration/Migration/Carrier/Evolution/FrozenInverse.lean) | [核验记录](Migration/Research/FrozenInverse/verification.json) |
| 非中心输入的共同近似右逆 | [证明](Migration/Research/HighInverse/README.zh.md) · [定理](Migration/Migration/Carrier/LongPeriod/HighInverse.lean) | [核验记录](Migration/Research/HighInverse/verification.json) |
| 中心微观方程的共同近似右逆 | [证明](Migration/Research/CenterInverse/README.zh.md) · [定理](Migration/Migration/Carrier/Center/CenterInverse.lean) | [核验记录](Migration/Research/CenterInverse/verification.json) |
| 用带权能量证明伴随方程的唯一性 | [证明](Migration/Research/AdjointUniqueness/README.zh.md) · [定理](Migration/Migration/Carrier/Macro/AdjointUniqueness.lean) | [核验记录](Migration/Research/AdjointUniqueness/verification.json) |
| 统一零频率的近似逆和一阶误差增益 | [证明](Migration/Research/TrialEquation/README.zh.md) · [定理](Migration/Migration/Carrier/Macro/TrialEquation.lean) | [核验记录](Migration/Research/TrialEquation/verification.json) |
| 连续时间输入的精确自由端点右逆 | [证明](Migration/Research/ContinuousInverse/README.zh.md) · [定理](Migration/Migration/Carrier/Macro/ContinuousInverse.lean) | [核验记录](Migration/Research/ContinuousInverse/verification.json) |
| 对角主部下的共同右逆与式（9.1） | [证明](Migration/Research/InverseEstimates/README.zh.md) · [定理](Migration/Migration/Carrier/Macro/InverseEstimates.lean) | [核验记录](Migration/Research/InverseEstimates/verification.json) |
| 变化主方向下的自由端右逆 | [证明](Migration/Research/OrthogonalSystem/README.zh.md) · [定理](Migration/Migration/Carrier/MovingFrame/OrthogonalSystem.lean) | [核验记录](Migration/Research/OrthogonalSystem/verification.json) |
| 全频率的主项近似右逆 | [证明](Migration/Research/PhysicalParametrix/README.zh.md) · [定理](Migration/Migration/Carrier/Assembly/PhysicalParametrix.lean) | [核验记录](Migration/Research/PhysicalParametrix/verification.json) |
| 移动周期单元的系数方程右逆 | [证明](Migration/Research/MovingCellInverse/README.zh.md) · [定理](Migration/Migration/Carrier/CellFourier/MovingCellInverse.lean) | [核验记录](Migration/Research/MovingCellInverse/verification.json) |
| 原法向方程的方向导数右逆 | [证明](Migration/Research/GeometricInverse/README.zh.md) · [定理](Migration/Migration/Carrier/Reconstruction/GeometricInverse.lean) | [核验记录](Migration/Research/GeometricInverse/verification.json) |
| 与原误差同一阶的多项式方程 | [证明](Migration/Research/PolynomialDefect/README.zh.md) · [定理](Migration/Migration/Carrier/Wiener/PolynomialDefect.lean) | [核验记录](Migration/Research/PolynomialDefect/verification.json) |
| 长周期上的精确背景解 | [证明](Migration/Research/ExactBackground/README.zh.md) · [定理](Migration/Migration/Carrier/Orbit/ExactBackground.lean) | [核验记录](Migration/Research/ExactBackground/verification.json) |
| 初始简单性和长度极限 | [证明](Migration/Research/HistoryGeometry/README.zh.md) · [定理](Migration/Migration/Carrier/Orbit/HistoryGeometry.lean) | [核验记录](Migration/Research/HistoryGeometry/verification.json) |
| 从收敛展开得到单周期古解 | [证明](Migration/Research/AncientCell/README.zh.md) · [定理](Migration/Migration/Carrier/Departure/AncientCell.lean) | [核验记录](Migration/Research/AncientCell/verification.json) |
| 精确指定末端负模投影 | [证明](Migration/Research/PrescribedExit/README.zh.md) · [定理](Migration/Migration/Carrier/Departure/PrescribedExit.lean) | [核验记录](Migration/Research/PrescribedExit/verification.json) |
| 原始几何方程的两组估计 | [证明](Migration/Research/PhysicalEstimates/README.zh.md) · [定理](Migration/Migration/Carrier/Release/PhysicalEstimates.lean) | [核验记录](Migration/Research/PhysicalEstimates/verification.json) |
| 一次收缩同时得到两条精确轨道 | [证明](Migration/Research/ExactRelease/README.zh.md) · [定理](Migration/Migration/Carrier/Release/ExactRelease.lean) | [核验记录](Migration/Research/ExactRelease/verification.json) |
| 指定投影的长时间轨道与式（12.8） | [证明](Migration/Research/RealizedProfile/README.zh.md) · [定理](Migration/Migration/Carrier/Terminal/RealizedProfile.lean) | [核验记录](Migration/Research/RealizedProfile/verification.json) |
| 与真实末态逐点相等的参考运动 | [证明](Migration/Research/ComparisonInput/README.zh.md) · [定理](Migration/Migration/Carrier/Comparison/ComparisonInput.lean) | [核验记录](Migration/Research/ComparisonInput/verification.json) |
| 变系数四阶方程的统一右逆 | [证明](Migration/Research/VariableInverse/README.zh.md) · [定理](Migration/Migration/Carrier/Damped/VariableInverse.lean) | [核验记录](Migration/Research/VariableInverse/verification.json) |
| 第一段比较的精确演化 | [证明](Migration/Research/FirstComparison/README.zh.md) · [定理](Migration/Migration/Carrier/Corrector/FirstComparison.lean) | [核验记录](Migration/Research/FirstComparison/verification.json) |
| 非零初值的一阶稳定性 | [证明](Migration/Research/LowTraceStability/README.zh.md) · [定理](Migration/Migration/Carrier/TraceSpace/LowTraceStability.lean) | [核验记录](Migration/Research/LowTraceStability/verification.json) |
| 第二段比较的精确演化 | [证明](Migration/Research/SecondComparison/README.zh.md) · [定理](Migration/Migration/Carrier/Macroscopic/SecondComparison.lean) | [核验记录](Migration/Research/SecondComparison/verification.json) |
| 同一条初始曲线上的严格分离 | [证明](Migration/Research/CommonUnits/README.zh.md) · [定理](Migration/Migration/Carrier/Macroscopic/CommonUnits.lean) | [核验记录](Migration/Research/CommonUnits/verification.json) |
| 同一时钟上的一条浸入曲线 | [证明](Migration/Research/AssembledFamily/README.zh.md) · [定理](Migration/Migration/Carrier/Junction/AssembledFamily.lean) | [核验记录](Migration/Research/AssembledFamily/verification.json) |
| 接缝时刻的法向速度 | [证明](Migration/Research/NormalPassages/README.zh.md) · [定理](Migration/Migration/Carrier/Junction/NormalPassages.lean) | [核验记录](Migration/Research/NormalPassages/verification.json) |
| 等速运动与连续速度 | [证明](Migration/Research/BalancedMotion/README.zh.md) · [定理](Migration/Migration/Carrier/ArcGauge/BalancedMotion.lean) | [核验记录](Migration/Research/BalancedMotion/verification.json) |
| 等速方程与严格间隙 | [证明](Migration/Research/EqualPassage/README.zh.md) · [定理](Migration/Migration/Carrier/ArcGauge/EqualPassage.lean) | [核验记录](Migration/Research/EqualPassage/verification.json) |
| 四阶主项与三阶余项 | [证明](Migration/Research/ThirdOrderBound/README.zh.md) · [定理](Migration/Migration/Carrier/Smoothing/ThirdOrderBound.lean) | [核验记录](Migration/Research/ThirdOrderBound/verification.json) |
| 正时间的任意阶空间正则性 | [证明](Migration/Research/PositiveTimeSpace/README.zh.md) · [定理](Migration/Migration/Carrier/Smoothing/PositiveTimeSpace.lean) | [核验记录](Migration/Research/PositiveTimeSpace/verification.json) |
| 两个接缝处的联合光滑性 | [证明](Migration/Research/JointRegularity/README.zh.md) · [定理](Migration/Migration/Carrier/Smoothing/JointRegularity.lean) | [核验记录](Migration/Research/JointRegularity/verification.json) |
| 一次切换与任意大的相对间隔 | [证明](Migration/Research/SingleSwitch/README.zh.md) · [定理](Migration/Migration/Carrier/NormalFlow/SingleSwitch.lean) | [核验记录](Migration/Research/SingleSwitch/verification.json) |
| 带周期位移的单胞怎样延拓到所有正时间 | [证明](Migration/Research/EternalAngle/README.zh.md) · [定理](Migration/Migration/Carrier/AffineCell/EternalAngle.lean) | [核验记录](Migration/Research/EternalAngle/verification.json) |
| 拼接为全时间光滑的自由单胞 | [证明](Migration/Research/GlobalRelease/README.zh.md) · [定理](Migration/Migration/Carrier/AffineCell/GlobalRelease.lean) | [核验记录](Migration/Research/GlobalRelease/verification.json) |
| 单胞松弛条件自动成立 | [证明](Migration/Research/AutomaticExit/README.zh.md) · [定理](Migration/Migration/Carrier/Flattening/AutomaticExit.lean) | [核验记录](Migration/Research/AutomaticExit/verification.json) |
| 任意转数闭浸入的一条全局自由弹性流 | [证明](Migration/Research/ClosedCurveFlow/README.zh.md) · [定理](Migration/Migration/Carrier/Ordinary/ClosedCurveFlow.lean) | [核验记录](Migration/Research/ClosedCurveFlow/verification.json) |
| 任意光滑闭浸入的普通参考流 | [证明](Migration/Research/ClosedReference/README.zh.md) · [定理](Migration/Migration/Carrier/Collar/ClosedReference.lean) | [核验记录](Migration/Research/ClosedReference/verification.json) |
| 半直线上的非线性周期图像 | [证明](Migration/Research/PeriodicGraph/README.zh.md) · [定理](Migration/Migration/Carrier/WaveFlow/PeriodicGraph.lean) | [核验记录](Migration/Research/PeriodicGraph/verification.json) |
| 非线性图像的三次漂移与一致高度下界 | [证明](Migration/Research/GraphFloor/README.zh.md) · [定理](Migration/Migration/Carrier/WaveFlow/GraphFloor.lean) | [核验记录](Migration/Research/GraphFloor/verification.json) |
| 相位周期问题的非线性解 | [证明](Migration/Research/PeriodicPhase/README.zh.md) · [定理](Migration/Migration/Carrier/WaveFlow/PeriodicPhase.lean) | [核验记录](Migration/Research/PeriodicPhase/verification.json) |
| 两段非线性周期图像的净增益 | [证明](Migration/Research/PairedGraphs/README.zh.md) · [定理](Migration/Migration/Carrier/WaveFlow/PairedGraphs.lean) | [核验记录](Migration/Research/PairedGraphs/verification.json) |
| 式（4.6）的高度残差与密度积分 | [证明](Migration/Research/IntegratedMass/README.zh.md) · [定理](Migration/Migration/Carrier/WaveFlow/IntegratedMass.lean) | [核验记录](Migration/Research/IntegratedMass/verification.json) |
| 内部波列的存在性与切换高度 | [证明](Migration/Research/InteriorPulse/README.zh.md) · [定理](Migration/Migration/Carrier/WaveFlow/InteriorPulse.lean) | [核验记录](Migration/Research/InteriorPulse/verification.json) |
| 式（4.6）在任意阶快时间导数下的估计 | [证明](Migration/Research/AllTimeOrders/README.zh.md) · [定理](Migration/Migration/Carrier/WaveFlow/AllTimeOrders.lean) | [核验记录](Migration/Research/AllTimeOrders/verification.json) |
| 连续函数空间中的式（4.12） | [证明](Migration/Research/PulseWindow/README.zh.md) · [定理](Migration/Migration/Carrier/TimeFourier/PulseWindow.lean) | [核验记录](Migration/Research/PulseWindow/verification.json) |
| 式（3.1）的厚度条件 | [证明](Migration/Research/ThinWindow/README.zh.md) · [定理](Migration/Migration/Carrier/SlowHeat/ThinWindow.lean) | [核验记录](Migration/Research/ThinWindow/verification.json) |
| 式（4.9）的全局傅里叶估计 | [证明](Migration/Research/OddFields/README.zh.md) · [定理](Migration/Migration/Carrier/HeatFourier/OddFields.lean) | [核验记录](Migration/Research/OddFields/verification.json) |
| 式（4.11）的无对数界 | [证明](Migration/Research/WeightedSlopeSquare/README.zh.md) · [定理](Migration/Migration/Carrier/TimeAlgebra/WeightedSlopeSquare.lean) | [核验记录](Migration/Research/WeightedSlopeSquare/verification.json) |
| 式（4.9）的局部傅里叶估计 | [证明](Migration/Research/LocalizedOddFields/README.zh.md) · [定理](Migration/Migration/Carrier/SpatialDifference/LocalizedOddFields.lean) | [核验记录](Migration/Research/LocalizedOddFields/verification.json) |
| 式（4.10）中两端抬升的全部估计 | [证明](Migration/Research/LiftEstimates/README.zh.md) · [定理](Migration/Migration/Carrier/EvenHeat/LiftEstimates.lean) | [核验记录](Migration/Research/LiftEstimates/verification.json) |
| 真实脉冲的两项热修正和切换常数 | [证明](Migration/Research/PulseBalance/README.zh.md) · [定理](Migration/Migration/Carrier/EvenHeat/PulseBalance.lean) | [核验记录](Migration/Research/PulseBalance/verification.json) |
| 切换高度的三阶主项和相对误差 | [证明](Migration/Research/CubicShift/README.zh.md) · [定理](Migration/Migration/Carrier/EvenHeat/CubicShift.lean) | [核验记录](Migration/Research/CubicShift/verification.json) |
| 整段过去时间的背景曲线与分离余量 | [证明](Migration/Research/PastEmbedding/README.zh.md) · [定理](Migration/Migration/Carrier/EvenHeat/PastEmbedding.lean) | [核验记录](Migration/Research/PastEmbedding/verification.json) |
| 修正估计如何推出式（4.1）和（4.2） | [证明](Migration/Research/TerminalTarget/README.zh.md) · [定理](Migration/Migration/Carrier/Correction/TerminalTarget.lean) | [核验记录](Migration/Research/TerminalTarget/verification.json) |
| 非线性修正的有限差分公式 | [证明](Migration/Research/Polarization/README.zh.md) · [定理](Migration/Migration/Carrier/Correction/Polarization.lean) | [核验记录](Migration/Research/Polarization/verification.json) |
| 从修正方程返回式（2.1） | [证明](Migration/Research/ExactChart/README.zh.md) · [定理](Migration/Migration/Carrier/Correction/ExactChart.lean) | [核验记录](Migration/Research/ExactChart/verification.json) |
| 两个加权界如何保证正质量和曲线简单 | [证明](Migration/Research/ChartPositivity/README.zh.md) · [定理](Migration/Migration/Carrier/Correction/ChartPositivity.lean) | [核验记录](Migration/Research/ChartPositivity/verification.json) |
| 不在转弯点除以正弦的求导法 | [证明](Migration/Research/TurnRegularity/README.zh.md) · [定理](Migration/Migration/Carrier/MaterialPhase/TurnRegularity.lean) | [核验记录](Migration/Research/TurnRegularity/verification.json) |
| 一个有界点就能保证整条相位曲线收缩 | [证明](Migration/Research/ShrinkingHistory/README.zh.md) · [定理](Migration/Migration/Carrier/MaterialPhase/ShrinkingHistory.lean) | [核验记录](Migration/Research/ShrinkingHistory/verification.json) |
| 把切换时刻移到内部并保留两阶误差界 | [证明](Migration/Research/InteriorSwitch/README.zh.md) · [定理](Migration/Migration/Carrier/MaterialPhase/InteriorSwitch.lean) | [核验记录](Migration/Research/InteriorSwitch/verification.json) |
| 从角度修正到原参数的普通弹性流 | [证明](Migration/Research/OrdinaryPassage/README.zh.md) · [定理](Migration/Migration/Carrier/MaterialPhase/OrdinaryPassage.lean) | [核验记录](Migration/Research/OrdinaryPassage/verification.json) |
| 从任意正厚度解直接提取公共质量主项 | [证明](Migration/Research/CommonMass/README.zh.md) · [定理](Migration/Migration/Carrier/MovingDensity/CommonMass.lean) | [核验记录](Migration/Research/CommonMass/verification.json) |
| 高频近似右逆的联合定理 | [证明](Migration/Research/HighSolutionOperator/README.zh.md) · [定理](Migration/Migration/Carrier/SpectralData/HighSolutionOperator.lean) | [核验记录](Migration/Research/HighSolutionOperator/verification.json) |
| 时变方程的精确右逆 | [证明](Migration/Research/ExactRightInverse/README.zh.md) · [定理](Migration/Migration/Carrier/MovingSolver/ExactRightInverse.lean) | [核验记录](Migration/Research/ExactRightInverse/verification.json) |
| 非线性修正方程的条件解 | [证明](Migration/Research/NonlinearSolver/README.zh.md) · [定理](Migration/Migration/Carrier/CorrectionEstimates/NonlinearSolver.lean) | [核验记录](Migration/Research/NonlinearSolver/verification.json) |
| 闭半轴上的嵌入图 | [证明](Migration/Research/PhysicalChart/README.zh.md) · [定理](Migration/Migration/Carrier/ChartRecovery/PhysicalChart.lean) | [核验记录](Migration/Research/PhysicalChart/verification.json) |
| 非线性嵌入图与终点公式 | [证明](Migration/Research/ActualChart/README.zh.md) · [定理](Migration/Migration/Carrier/ProfileConstruction/ActualChart.lean) | [核验记录](Migration/Research/ActualChart/verification.json) |
| 收缩相位和接续普通流 | [证明](Migration/Research/ActualReference/README.zh.md) · [定理](Migration/Migration/Carrier/MatchedFlow/ActualReference.lean) | [核验记录](Migration/Research/ActualReference/verification.json) |
| 从初始局部误差控制末时刻高度 | [证明](Migration/Research/DiskComparison/README.zh.md) · [定理](Migration/Migration/Carrier/RelativeGraph/DiskComparison.lean) | [核验记录](Migration/Research/DiskComparison/verification.json) |
| 初始曲线简单的正惩罚迁移 | [主定理](PenalizedMigration/PenalizedMigration/Carrier/EmbeddedPenalty.lean) · [导读](PenalizedMigration/Research/EmbeddedPenalty/README.zh.md) · [核验记录](PenalizedMigration/Research/EmbeddedPenalty/verification.json) | 每个有界非负系数区间可共用初值、观察时间和严格余量。可预先指定方向，指定长度须满足证明中的尺度条件。 |
| 初始曲线简单的自由迁移 | [主定理](Migration/Migration/Carrier/WeightedOval/EmbeddedMigration.lean) · [导读](Migration/Research/EmbeddedMigration/README.zh.md) · [核验记录](Migration/Research/EmbeddedMigration/verification.json) | 初始长度与所需间隔可独立指定。解析证明使用精确周期图解与加权比较，后续曲线允许自交。 |
| 高应力极限 | [椭圆或直径](SolitonClassification/Research/Limits/README.zh.md) · [径向运动](SolitonClassification/Research/Radial/README.zh.md) | 已核验[直径拼接](SolitonClassification/Research/Chain/README.zh.md)、[时长、相位与能量求和](SolitonClassification/Research/Duration/README.zh.md)和[周期奇偶性与变差](SolitonClassification/Research/Cyclic/README.zh.md)。 |
| 直径极限的实现 | [完整构造](SolitonClassification/Research/DiameterLimit/README.zh.md) · [主定理](SolitonClassification/Research/DiameterTheorem/README.zh.md) | 已核验两两不相似的转数一原始闭合纯膨胀解、全周期的零应力弧与非零回程、归一化长度和拐点比极限，以及渐近拐点比的最小性。 |
| 周期长度、能量与拐点数 | [弧段误差](SolitonClassification/Research/ArcEstimates/README.zh.md) · [周期公式](SolitonClassification/Research/Inflections/README.zh.md) · [精确计数与二阶误差](SolitonClassification/Research/PhasePeriod/README.zh.md) | 已核验[长度](SolitonClassification/Research/Period/README.zh.md)、[能量及乘积](SolitonClassification/Research/Bending/README.zh.md)的下界与取等条件，以及[能量三次方上界](SolitonClassification/Research/Ellipse/README.zh.md)和[拐点数二次方上界](SolitonClassification/Research/Inflections/README.zh.md)。 |
| 有界转角与应力间隙 | [间隙和归一化漂移](SolitonClassification/Research/StressGapLaw/README.zh.md) · [最近半周公式](SolitonClassification/Research/AngleGap/README.zh.md) | 在任意尺度下，最小应力与最大应力之比有统一正下界，或最小应力的三次方至多为膨胀系数乘最大应力的常数倍。 |
| 零转角与最小应力 | [任意尺度下的估计](SolitonClassification/Research/ZeroTurnBound/README.zh.md) | 周期相似支撑的总转角为零且曲率非常数时，最小应力的三次方至多为膨胀系数乘最大应力的常数倍。 |
| 高应力下的自交点数 | [从拐点数到横截双点数](SolitonClassification/Research/CollisionCount/README.zh.md) | 固定绝对转数 $N\ge1$ 和正的相对应力下界。应力充分大时，最短周期内 $2M$ 个拐点对应 $M(N-1)$ 个不同的横截双点，无需镜面对称。[小交角奇偶律](SolitonClassification/Research/NarrowCount/README.zh.md)给出夹角趋于零的双点数和统一的双边估计。 |
| 高应力下的嵌入性 | [局部间距和三个无自交判据](SolitonClassification/Research/Loops/README.zh.md) | 已核验一圈非退化椭圆极限推出原曲线最终无自交。给定统一的正应力下界，已核验[转数为正负一时的嵌入性和有界转数下的五项公式](SolitonClassification/Research/TurningLaw/README.zh.md)。[支撑周期的推广](SolitonClassification/Research/SupportLaw/README.zh.md)包括非圆极限的半圈条件。 |
| 旋转率的指数衰减 | [正应力下界](SolitonClassification/Research/PitchLimit/README.zh.md) · [任意阶矩](SolitonClassification/Research/MomentBound/README.zh.md) | 已核验周期支撑及闭曲线的尺度不变估计。常数仅依赖最小与最大应力之比的正下界，不限制周期长度。 |
| 零转数与非零旋转系数 | [主定理与审计](SolitonClassification/Research/RotatingExpanders/README.zh.md) · [构造步骤](SolitonClassification/Research/RotatingFamily/README.zh.md) | 两种旋转方向均有全时纯法向流，可指定任意充分大的偶数拐点数。给出交角、长度、密度及旋转率的首项极限。 |
| 接近最短长度的闭解 | [核验索引](SolitonClassification/Research/LengthExcess/README.zh.md) · [三个旋转极限](SolitonClassification/Research/PitchQuantization/README.zh.md) | 达到首项下界的任意闭曲线序列满足旋转系数的三值律和横向偏移的平方和公式。 |
| 闭合周期的对数下界 | [一致下界与达到条件](SolitonClassification/Research/AttainmentCriterion/README.zh.md) · [Lean 主定理](SolitonClassification/SolitonClassification/Excess/LogarithmicLower.lean) | 允许任意闭合周期，无转数或最小应力假设。[两种旋转方向的解族](SolitonClassification/Research/SharpLength/README.zh.md)都达到最优系数，可指定充分大的偶数拐点数。 |
| 长度绝对误差趋零时的转数 | [端点与转角](SolitonClassification/Research/WindingLaw/README.zh.md) · [Lean 定理](SolitonClassification/SolitonClassification/Excess/WindingLaw.lean) | 转数最终只能为 $-1,0,1$。已核验旋转系数的平方律与带符号的横向偏移公式，零转数要求非零旋转系数。 |
| 近最短闭解的分类 | [已验证的步骤](SolitonClassification/Research/NearMinimum/README.zh.md) | 沿径向回程寻找中心，按振荡段内的拐点数区分端点。各步骤覆盖范围详见索引。 |
| 支撑周期与相位方程 | [周期对应与平均化](SolitonClassification/Research/PhaseField/README.zh.md) · [多次振荡](SolitonClassification/Research/Multiple/README.zh.md) | [双拐点刚性](SolitonClassification/Research/SingleCycle/README.zh.md)保证所有旋转系数非零的解都满足[五项下界](SolitonClassification/Research/SupportFloor/README.zh.md)，允许最小应力为零。 |
| 双拐点支撑周期 | [完整有向分类](SolitonClassification/Research/AngleClass/README.zh.md) · [实际闭曲线](SolitonClassification/Research/RealCycle/README.zh.md) | 已核验两个解析分支、按实转角的唯一性、覆盖次数、转数为正负一时的嵌入性和[应力的有界误差公式](SolitonClassification/Research/ShortLaw/README.zh.md)。 |
| 支撑周期的转角 | [二阶转角的实数与复数极限](SolitonClassification/Research/RotationLaw/README.zh.md) | [有界转角公式和三个反推结论](SolitonClassification/Research/BoundedAngle/README.zh.md)允许混合旋转与圆形端点。假定应力比有固定正下界，周期或转角有界，排除双拐点支撑族。 |
| 高频反射构造 | [光滑平均](SolitonClassification/Research/SmoothAveraging/README.zh.md) | 已核验同一参数邻域的解与一阶参数导数一致收敛。已核验[极限单根下的一致求根与残差估计](SolitonClassification/Research/SmoothShooting/README.zh.md)。[第一个反射条件](SolitonClassification/Research/FirstShooting/README.zh.md)已求解，包含端点漂移积分的一阶收敛。已核验[精确直角与同转角双支](SolitonClassification/Research/TurnSelection/README.zh.md)的弧段及[全局反射](SolitonClassification/Research/GlobalReflection/README.zh.md)，已恢复[闭合曲线和简单拐点计数](SolitonClassification/Research/PhysicalReturns/README.zh.md)。 |
| 高应力下的具体解族 | [相位符号定理](SolitonClassification/SolitonClassification/IncomingSign.lean) | 已核验[最小应力判据与轴比选择](SolitonClassification/Research/AxisChoice/README.zh.md)、[圆形处的相邻振荡判据](SolitonClassification/Research/Response/README.zh.md)、[实际曲线的非圆极限轴比](SolitonClassification/Research/Eccentric/README.zh.md)、[旋转误差和极限积分](SolitonClassification/Research/MixedFlux/README.zh.md)、[二阶校正与六个漂移系数](SolitonClassification/Research/SecondDrift/README.zh.md)、[轴比方程和角度函数](SolitonClassification/Research/Oscillator/README.zh.md)。[非圆嵌入族与同计数双支](SolitonClassification/Research/FirstReturn/README.zh.md)已有最小周期证明。固定绝对绕数和最小相对应力的正下界，在充分高应力下，原始曲线的[互素性和旋转群阶数](SolitonClassification/Research/PrimitivePeriods/README.zh.md)不要求镜面对称。在指定范围内，充分大的拐点半数与绕数互素时，[镜面对称形状恰有三类](SolitonClassification/Research/ThreeShapes/README.zh.md)。证明包含[三个代表](SolitonClassification/Research/ThreeLower/README.zh.md)、[任意镜面点的两种极限](SolitonClassification/Research/ParameterLimits/README.zh.md)与[长周期类的穷尽性](SolitonClassification/Research/LongExhaustion/README.zh.md)。三种代表的[整圈极限](SolitonClassification/Research/WholeOutline/README.zh.md)给出一个圆和两条趋于同一椭圆的曲线。[各次返回的局部交点](SolitonClassification/Research/EachReturn/README.zh.md)已换回原曲线。已把相反相位的[二阶分离系数](SolitonClassification/Research/SignedSeparation/README.zh.md)落实到实际取样。一般轮廓的[相似系数恢复与镜面判据](SolitonClassification/Research/IntrinsicGenerator/README.zh.md)和[图像旋转群的阶数](SolitonClassification/Research/RotationGroup/README.zh.md)也已核验。 |
| 高应力下的极限与计数 | [分类范围](AnalyticApproach.zh.md) | 已核验[实际转角的根数](SolitonClassification/Research/FiniteAngles/README.zh.md)、[反射解族在紧区间的各阶收敛](SolitonClassification/Research/CompactBranch/README.zh.md)、[缩放弧长下的椭圆极限](SolitonClassification/Research/ArcEllipse/README.zh.md)、[整周期的 Hausdorff 极限](SolitonClassification/Research/WholeImages/README.zh.md)、[椭圆的位置公式和相位区间收敛](SolitonClassification/Research/EllipseImage/README.zh.md)、[转角下界可达与任意内点应力比](SolitonClassification/Research/AllRatios/README.zh.md)及[同计数双支的图像不等价与有限交集](SolitonClassification/Research/DistinctImages/README.zh.md)。 |

具体的高能形状清单、第三能级的数值和正维解族是否存在仍是研究问题。
