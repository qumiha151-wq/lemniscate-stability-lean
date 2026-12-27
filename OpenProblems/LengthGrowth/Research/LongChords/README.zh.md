# 单尺度弦长与相位极限

[长度问题](../../README.md) · [判据原稿](ChordLoss.md) · [长弦估计](VariationalChords.md) · [相位坐标](PhaseCoordinates.md)

以下各行区分已经形式化的命题和适用条件。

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
