# 单尺度弦长与相位极限

[长度问题](../../README.md) · [判据原稿](ChordLoss.md) · [长弦估计](VariationalChords.md) · [相位坐标](PhaseCoordinates.md)

## 先看四个结论

| 原稿 | 结论和条件 |
| --- | --- |
| [L1 正应力下的相位](MacroscopicPhase.md) | [共同子列与有界耗散切片](../MacroscopicPhase/README.zh.md)。归一化长度和应力有双侧界。 |
| [L2 相位坐标](PhaseCoordinates.md) | [物理时间中的能量和长度](../OptimalVelocity/README.zh.md)与[带标记的误差极限](../MarkedSquare/README.zh.md)。内部物理时间没有奇异能量损失。 |
| [L3 长度恢复](LengthRecovery.md) | [同一子列上的长度与应力](../ActualRecovery/README.zh.md)。一致性限于内部紧时间区间。 |
| [L4 允许应力为零](PhaseThroughZeros.md) | [总定理](../ZeroConclusion/README.zh.md)与[逐步证明](../PhaseThroughZeros/README.zh.md)。额外假设为式（2），已有极限时可直接使用式（9）。 |

原稿的闭时间段光滑在初端按存在局部光滑延拓理解。延拓在负时间无须满足演化方程。允许应力为零时，极限位置可以有空间跳跃。L4 只对截断相位给出正物理时长上的严格性。

## 正应力情形和长弦估计的证明步骤

| 推导与复核 | Lean 中的结论 |
| --- | --- |
| [单尺度弦长和展开角](../DevelopmentLoss/README.zh.md) | 真实流的弦长等价判据、展开角损失的两向估计和任意接缝。 |
| [展开方程与传递算子](../TransferMinimum/README.zh.md) | 任意初角的全局解、三种有界性表述和固定接缝的精确最小值。 |
| [相似运动的相位密度](../PhaseDensity/README.zh.md) | 从空间方程和相位演化的二次恒等式出发，用周期极值证明密度固定。 |
| [逆相位坐标与椭圆](../HarmonicMotion/README.zh.md) | 从两个分量方程推导相位固定，构造全局参数变换并接到谐振子分类。 |
| [相位椭圆分类的两个方向](../EllipseConverse/README.zh.md) | 允许参数随时间改变。由原相位方程推导分类，并构造任意覆盖次数和相位周期的椭圆解。 |
| [长弦的空间变分问题](../FreeDiscrepancy/README.zh.md) | 一维加权变差的最小解、局部常值性质和接触点导数。 |
| [子弧误差与应力积分](../ArcStress/README.zh.md) | 用周期截断、局部曲率恒等式和滑动平均控制应力项。 |
| [时间变分和弧长换元](../ChargeFlux/README.zh.md) | 用在同一时刻相等的上下界证明连续性，并消去外力的空间导数。 |
| [终时加权变差](../TerminalCharge/README.zh.md) | 通过能量耗散和接触时刻比较，得到终时极小值上界。 |
| [长弦和子弧总长](../CoherentArcs/README.zh.md) | 平均弦长的 $H^{-2/3}$ 估计、归一化极限和不交子弧总长。 |
| [相位切片的耗散与时间链式法则](../PhaseTimeTrace/README.zh.md) | 闭合条件给出四次根估计所需的常数，满测时间集上的下支撑给出绝对连续延拓。 |
| [有效相位方程的能量与长度](../PhaseBalance/README.zh.md) | 在正则切片上使用两个下支撑，证明能量和长度恒等式、严格单调性以及四次根上界。 |
| [相位曲线的空间导数与每时刻积分](../PhaseContinuity/README.zh.md) | 通过时间分割、平方可积空间的完备性和子区间测试，识别每个物理时刻的能量与长度。 |
| [逆时间变换与能量损失测度](../PhaseLoss/README.zh.md) | 从正速度时刻的匹配得到内部逆变换，排除停时集合，并验证连续测试函数下的能量损失收敛。 |
| [二次区间平均的空间误差](../ChordWork/README.zh.md) | 以弦和局部方差计算移动平均的各项，验证输运抵消和随半径变化的误差界。 |
| [移动半径的时间积分界](../MovingChords/README.zh.md) | 从移动端点求导得到变半径弦长的累计误差，并证明内部时刻的缩放耗散趋于零。 |
| [归一化应力变量的一致强收敛](../StrongStress/README.zh.md) | 通过稍晚正则时刻的比较、区间测试与平方范数单侧上界，识别整个内部紧区间的空间强极限。 |
| [原应力与长度恢复](../LengthFromStress/README.zh.md) | 反演得到原应力的空间强收敛，从周期原函数推出长度误差，并验证内部紧区间上的一致极限。 |
| [弯曲坐标的时间连续性与长度换元](../CoordinateLength/README.zh.md) | 沿移动提升延拓空间导数，核对每个内部时刻的两种长度积分。 |
| [从 Frenet 方程到有限频率的平均估计](../FiniteFrame/README.zh.md) | 用有界原函数证明局部弧长界，并由空间方程构造平均估计所需的全部数据。 |
| [振荡器相位、绕数与极限周期](../WindingPeriod/README.zh.md) | 构造无奇点的相位提升，证明受力误差、绕数不变及正极限周期的提取。 |
| [从真实曲线能量到公共时钟](../PhysicalConvergence/README.zh.md) | 验证耗散增长率、物理时钟的紧性和极限能量关系，并在匹配条件下返回物理时间。 |
| [公共时钟下的位置紧致性](../PositionCompactness/README.zh.md) | 固定尺度的双重平均控制位置运动，同时抽取两个分量、物理时间和能量的一致收敛子列。 |
| [耗散有界的移动时刻与原应力恢复](../MovingStress/README.zh.md) | 由原函数识别极限位置导数，验证闭区间两端的导数和正下界，再对两个分量作一致反演。 |
| [时钟速度与加权可测选取](../ActiveTimes/README.zh.md) | 对全部可积测试函数验证时钟速度的弱星收敛，证明正速度集合的覆盖及加权平方距离的积分收敛。 |
| [整个空间周期的加权应力恢复](../WeightedStress/README.zh.md) | 构造强可测的二维极限应力，并验证全周期最大误差平方的加权积分趋于零。 |
| [耗散有界时的端点相位公式](../EndpointPhase/README.zh.md) | 建立弯曲坐标到弧长振荡器的换元，利用整圈抵消证明几何相位在任意耗散有界的移动时刻收敛。 |
| [从材料参数构造弯曲坐标](../BendingTransport/README.zh.md) | 由密度的局部平衡构造零均值输运规范，证明逆映射的时间导数和移动标签下的速度换元。 |
| [同一材料标签下的两条坐标分量](../FrameConstants/README.zh.md) | 把曲率、应力及移动标签下的速度变换到同一标架，并由长度和应力下界给出统一常数。 |
| [闭曲线的几何代入与局部平衡](../MaterialBalance/README.zh.md) | 从实际法向自由弹性流推出材料标架和任意子弧的通量恒等式，核对质量和耗散缩放。 |
| [沿实际自由弹性流追踪弧长和相位](../PhysicalWinding/README.zh.md) | 把两条坐标、应力、弧长与绕数估计接到同一条流，并处理初始端点。 |
| [共同子列和活跃时刻的相位](../ActivePhase/README.zh.md) | 在同一子列上证明实际流的强应力恢复、耗散有界的移动时刻和正钟速处的相位等式。 |
| [用振子矩递推得到角度投影](../TranslationProjection/README.zh.md) | 以偶多项式递推和周期矩恒等式检验两个平移方向，避免求解端点退化方程。 |
| [三次曲率测试的周期通量](../CubicBudget/README.zh.md) | 把空间分部积分合成一个周期导数，验证角度算子、余项和端点项的统一估计。 |
| [实际流上的三次测试相消](../CubicCancellation/README.zh.md) | 由力和曲率的实际导数、端点连续性和能量损失推出角度测试时间原函数的一致收敛。 |
| [随应力变化的测试方向](../PeriodicTests/README.zh.md) | 用可测选取、对角收敛和周期平均处理固定测试与应力方向之间的转换。 |
| [应力权重与一致逼近](../StressWeights/README.zh.md) | 把角度测试落实到曲率标记，核对应力分量并保留时钟速度权重。 |
| [真实曲线序列的平移投影](../MaterialProjection/README.zh.md) | 用紧覆盖和逐次截断证明原稿式 (9) 的积分相消结论。 |
| [局部相位平均和法向二次矩](../NormalMoments/README.zh.md) | 用三个显式周期原函数识别极限长度密度及法向二次矩。 |
| [局部耗散的对偶下界](../LocalDissipation/README.zh.md) | 从实际曲线的法向投影出发，用可测时间集合识别耗散下界和总损失率。 |
| [全部连续空间测试的共同损失极限](../SimultaneousTests/README.zh.md) | 用正线性泛函构造局部损失，选取共同子列并统一对偶下界的零测例外集。 |
| [应力正则性和局部耗散下界](../SharpDissipation/README.zh.md) | 从共同对偶估计推出应力的平方可积导数，验证式 (10) 的两个系数和所有非负连续权重。 |
| [速度的精确分解和应力做功](../ProjectedWork/README.zh.md) | 用零均值原函数处理输运项，核对式 (11) 有限频率的所有余项和主项的双侧截断极限。 |
| [极限速度中的力项](../EffectiveForce/README.zh.md) | 去掉双侧截断，验证带质量倒数的力项极限及式 (11) 中全部显式余项的消失。 |
| [同一损失下的位置演化](../ClockMotion/README.zh.md) | 验证式 (11) 的弱形式。两个位置分量在每个时钟时刻的增量都由同一损失和应力导数给出。 |
| [在同一时刻测试弦的变化](../SimultaneousMotion/README.zh.md) | 由空间输运和力的平方估计控制时间差商，统一连续测试的时间例外集。 |
| [有限弦长的局部相位公式](../ChordTransport/README.zh.md) | 从实际弱方程推导带测试函数的弦相位导数，保留损失的集中部分。 |
| [集中损失的局部估计](../ConcentratedLoss/README.zh.md) | 跨点分弦直接给出有符号的修正量及其尺度导数，适用于任意正损失泛函。 |
| [停钟部分的尺度选择和两次极限](../StoppedTransport/README.zh.md) | 在整个时间区间上选取同一列弦长，验证停钟上界的可测性、支配估计和两次极限。 |
| [正速度时刻的切向量与二阶弦差分](../WeakPairing/README.zh.md) | 从实际应力恢复周期切向量，证明其空间导数与二阶弦差分的平方积分界。 |
| [正速度时刻的两次极限](../ActiveRate/README.zh.md) | 依次完成带权相位导数的弦长极限和正则化极限，给出两次时间积分所需的支配界。 |
| [式 (13) 中的局部耗散差额](../PhaseDeficit/README.zh.md) | 将带权相位导数写成输运、空间通量与局部耗散差额三项，并验证等号条件。 |
| [正应力下的极限相位](../MacroscopicPhase/README.zh.md) | 由原曲线列选出公共子列，证明式 (2) 的相位不增、耗散有界切片公式及物理时间内部的相位恒等式。 |
| [相位的局部守恒](../PhaseTranslation/README.zh.md) | 证明式 (8) 的局部守恒、正速度处的局部耗散等号与相位坐标平移速度的可积性。 |
| [相位原函数的空间与时间导数](../PhaseVelocityBounds/README.zh.md) | 固定相位平移，验证周期增量及连续空间测试下的演化，并控制相位密度与附加通量。 |
| [位置和相位原函数的公共时间导数](../PhaseChannels/README.zh.md) | 控制空间平方范数下的时间增量，统一所有平方可积空间测试的满测时刻。 |
| [相位坐标中的平坦区间](../PhasePullback/README.zh.md) | 不要求逆映射光滑，直接验证式 (9) 的良定义性、连续性以及式 (10) 所需的双时刻换元。 |
| [相位坐标的输运抵消](../TransportLaw/README.zh.md) | 由双时刻公式和空间导数的强收敛子列验证式 (10)，同时处理两个坐标。 |
| [正则切片的空间换元](../SpatialCosts/README.zh.md) | 核实周期接缝、导数平方积分以及式 (11)–(12) 所需的速度和能量测试界。 |
| [极限曲线的钟时方程](../ClockedPhase/README.zh.md) | 由 L1 得到式 (11) 与式 (12) 的逐切片估计，验证闭合、能量、速度以及停钟时两坐标的弱导数。 |
| [停钟与物理时间演化](../PhaseRealization/README.zh.md) | 证明同一物理时刻的曲线一致，处理右逆跳跃，验证能量恒等式在实际极限上的全部运动与正则性条件。 |
| [物理能量、长度与耗散测度](../OptimalVelocity/README.zh.md) | 核实式 (2)–(3)，排除内部时间集中，验证应力耗散等号和两个相位投影系数。 |
| [小集合上无力集中](../MarkedConcentration/README.zh.md) | 在随序列变化的带标记集合上，从质量趋零推出内部加权力平方积分趋零。 |
| [带标记测度的轨道平均](../MarkedLimit/README.zh.md) | 还原三个原流标记，对每个连续测试及每个可测钟时集合证明弱收敛。 |
| [带标记的力平方误差](../MarkedSquare/README.zh.md) | 核验 L2 第五节对任意连续标记测试的平方误差极限，使用同一子列与同一局部耗散测度。 |
| [原曲线的长度恢复](../MaterialRecovery/README.zh.md) | 对 L3 原流确定同一组物理时间和弯曲坐标，核验内部紧时间区间上的长度一致收敛。 |
| [原流长度和应力](../ActualRecovery/README.zh.md) | 完成 L3。在每个内部紧时间区间核实原曲线长度的一致收敛、长度导数及完整应力向量的强收敛。 |
