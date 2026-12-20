# 直径极限构造的 Lean 证明

[主定理](../DiameterTheorem/README.zh.md)给出无穷多个转数为一的原始闭合纯膨胀解。缩放后的极限路径沿同一直径往返，去程出现一整段零应力。下表按证明顺序列出各环节。

| 环节 | 证明内容 | 入口 |
| --- | --- | --- |
| 同时求解多个方程 | 有限维长方体上的介值定理 | [组合证明](../CubicalMiranda/README.zh.md) |
| 首次触边 | 允许其余方程只在主方程达标的闭集上连续 | [停止时刻与射击](../StoppedShooting/README.zh.md) |
| 角度的两侧符号 | 原方程上的平方和恒等式与定量界 | [修正能量](../RadialSign/README.zh.md) |
| 初始参数盒 | 任意固定初段上的联合连续性、直线扰动界和边界方向 | [初始段](../RayLaunch/README.zh.md) |
| 长段延拓 | 单个标量约束控制整条轨道，触边时严格向外 | [能量与边界](../RayEnergy/README.zh.md) |
| 两端指数估计 | 角度的两侧余量与入口的负投影 | [长段衰减](../RayWeights/README.zh.md) |
| 长弧存在定理 | 任给充分大的长度和足够小的中部角度，同时命中主目标并保证负投影 | [长径向弧](../RadialArcs/README.zh.md) |
| 去程极限 | 物理位置的固定误差界、单位速度直线和零应力的一致极限 | [去程位置与应力](../RayTracking/README.zh.md) |
| 换向时的局部增长 | 用法向支撑的平方检测弯曲，得到统一的单步增量 | [短区间估计](../LocalGain/README.zh.md) |
| 换向段的正应力 | 从初值数据直接得到固定时间上的线性增长下界 | [换向定理](../Transition/README.zh.md) |
| 回程紧性 | 只需起点界即可提取局部一致收敛子列 | [紧性与极限初值](../OpenLimits/README.zh.md) |
| 回程极限 | 位置按常速返回，应力为抛物线，两端点也有一致收敛 | [完整回程公式](../ReturnLimit/README.zh.md) |
| 实值应力角 | 回程角度趋向中部角度加上半圈，排除额外整圈 | [实值角度](../ReturnHeading/README.zh.md) |
| 振子相位 | 连续选择实值相位，精确恢复两个振子坐标 | [相位恒等式](../PhaseLift/README.zh.md) |
| 相位极限 | 从换向起点开始的一致收敛与正时间区间上的单调性 | [相位积分](../PhaseAveraging/README.zh.md) |
| 同时射击 | 每个充分大的整数都给出满足三个末端条件的达标轨道 | [末端方程](../MatchedShots/README.zh.md) |
| 反射闭合 | 光滑的闭合纯膨胀解，最小周期和转数一 | [闭合曲线](../ClosedRays/README.zh.md) |
| 长度极限 | 最大应力、长度尺度及归一化长度的精确极限 | [最大应力与长度](../TripLimits/README.zh.md) |
| 全周期极限 | 直径往返，整段零极限应力和非零回程 | [往返路径](../WholePath/README.zh.md) |
| 零点计数 | 每周期拐点数与四倍振荡指标之差的定量上界 | [计数误差](../WaveCount/README.zh.md) |
| 精确常数与相似类 | 转数为一的原始解达到最小渐近拐点比，且图像两两不相似 | [主定理](../DiameterTheorem/README.zh.md) |

完整的构造、极限和最优性结论见[主定理](../DiameterTheorem/README.zh.md)。
