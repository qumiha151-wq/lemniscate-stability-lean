# 允许应力为零的相位不等式

[原稿](../LongChords/PhaseThroughZeros.md) · [总清单](../../../Completion.zh.md)

L4 已完成。[总定理与核验命令](../ZeroConclusion/README.zh.md) · [Lean 源码](../../LengthGrowth/LongChords/ZeroConclusion.lean) · [审计记录](../ZeroConclusion/verification.json)

小应力下的加权耗散界是定理的条件。允许位置极限有空间跳跃。原相位在所有时钟时刻不增。只对正截断参数和正的物理时长断言严格下降。

| 已核验部分 | 结论 |
| --- | --- |
| [物理坐标](../ZeroSequence/README.zh.md) | 在没有应力正下界时建立两坐标的有限尺度方程。 |
| [位置的紧性](../ZeroCompactness/README.zh.md) | 同一子列上，两坐标均在时钟上一致地按空间 L¹ 收敛，极限逐时有界变差。 |
| [有界耗散切片](../ZeroCorrection/README.zh.md) | 应力在空间上一致预紧，正应力弧上的切向校正误差随尺度消失。 |
| [应力恢复](../ZeroVisits/README.zh.md) | 零点集为零测集，正应力处恢复空间导数，任意有界耗散切片及带权应力极限成立。 |
| [振荡平均](../ZeroModes/README.zh.md) | 使用应力平方加权的周期原函数，消去低应力处对全局相位提升的依赖。 |
| [实际相位极限](../ZeroPhase/README.zh.md) | 在任意有界耗散的移动时刻上得到原稿相位公式，并识别物理时钟前进处的相位。 |
| [正应力短弧上的长度与法向二次矩](../ZeroIntervals/README.zh.md) | 在原应力坐标中算出两个法向二次矩，并在正应力闭区间撤去权重。 |
| [应力穿过零点的绝对连续性](../ZeroSpatial/README.zh.md) | 对每个有界耗散的移动时刻极限证明两应力分量在整个周期绝对连续。 |
| [式 (8) 的带权空间下界](../ZeroSquare/README.zh.md) | 对耗散有界的移动时刻序列证明原流带权耗散的下极限估计，保留 3/2 与 3 两个系数。 |
| [时钟上的带权下极限](../ZeroPayment/README.zh.md) | 把式 (8) 的空间估计传到任意可测时间段，处理退化时钟和空间导数的可测性。 |
| [小应力条件 (2) 推出 (9)](../ZeroSmall/README.zh.md) | 用原流变量验证每个正则化权重的积分换元，撤去正则化后得到空间及时间可积性。 |
| [式 (7) 的角向投影](../ZeroProjection/README.zh.md) | 三次曲率测试只用上界及弯曲质量正下界。把零应力纤维纳入同一个力投影结论。 |
| [极限速度的识别](../ZeroVelocity/README.zh.md) | 对空间连续周期测试及可测时间集合识别原流的正则速度极限，保留时钟速度及弯曲质量因子。 |
| [速度的平方可积性和短弧控制](../ZeroGrid/README.zh.md) | 证明极限速度平方可积。有限速度配对在有界变差和空间 L¹ 误差趋零时保持稳定。 |
| [随曲线变化的测试函数](../ZeroPairing/README.zh.md) | 将正则速度的弱收敛推广到具有统一空间变差上界的移动测试函数。 |
| [截断相位与弦段拆分](../ZeroSplit/README.zh.md) | 沿弦长同比例拆分平滑参数，在每个尺度保留非负的局部损失。 |
| [输运项的尺度积分](../ZeroScale/README.zh.md) | 在有限曲线上验证两个端点的系数、平均项抵消和尺度边界项。 |
| [时钟下的相位增量](../ZeroSlab/README.zh.md) | 将链式法则和变质量公式落实到实际曲线，核对任意固定时间与尺度区间上的积分。 |
| [有限曲线的尺度不等式](../ZeroFinite/README.zh.md) | 控制端点通量与压力修正，在任意固定的正尺度区间得到随 ε 消失的误差。 |
| [固定尺度上的极限](../ZeroScore/README.zh.md) | 验证式（13）的正则速度项、任意时钟端点的相位和位置代表的可测性。 |
| [穿越权重与短弦极限](../ZeroSmallChord/README.zh.md) | 正应力处保留平方损失，求出短弦权重极限。 |
| [任意端点与尺度边界](../ZeroDyadic/README.zh.md) | 短弦极限、损失下界和相邻尺度抵消。 |
| [短回返的分部积分](../ZeroLoad/README.zh.md) | 用反正切原函数直接估计距离权重，处理任意多个零点。 |
| [高应力区间的方向控制](../ZeroQuiet/README.zh.md) | 第五次幂判别、反演及梯度差估计。 |
| [滑动区间上的回返估计](../ZeroWindows/README.zh.md) | 交换弦端点，合并两种应力情形并积分。 |
| [正则速度的配对](../ZeroResponse/README.zh.md) | 尺度平均的加权平方界、截断极限和时间控制。 |
| [短弦极限与平滑不等式](../ZeroSmoothed/README.zh.md) | 正则项在时钟的 L¹ 中收敛，任意两个时钟端点间的平滑不等式成立。 |
| [去掉平滑参数](../ZeroCapped/README.zh.md) | 反演微分的统一估计、损失和任意端点的极限。 |
| [式（19）与严格下降](../ZeroStrict/README.zh.md) | 核定两个耗散系数，证明正物理时长上的截断相位严格下降。 |
| [无截断相位与总定理](../ZeroConclusion/README.zh.md) | 共同子列、全时钟相位不增、式（19）与总定理核验入口。 |

各页附 Lean 入口及编译记录。整项验收以总清单为准。
