# 转数为零的旋转膨胀解

[英文研究稿](../HighStress/RotatingRadialWave.md) · [旋转与最短长度合并稿](../HighStress/RotatingExpanders.tex) · [自相似分类](../../README.md)

研究稿要求膨胀率为正、旋转率非零的闭曲线。转数记录沿曲线走完一圈时切向量的总转角，旋转系数则描述形状怎样随时间转动。两者可以分别检验。

**[主定理](../../SolitonClassification/Spiral/RotatingExpanders.lean)**　每个充分大的偶数都能实现为最小正周期内的单纯拐点数。两个旋转方向均可实现。曲线恰好两次经过中心，交角趋于直角。

[主定理与审计](../RotatingExpanders/README.zh.md) · [首项公式](../EvenRotations/README.zh.md) · [相似类](../InfiniteFamily/README.zh.md)

## Lean 证明

| 步骤 | 结论 |
| --- | --- |
| [中心回返与最短周期](../RotatingReturn/README.zh.md) | 验证反向延拓、零转数、最小周期及非零旋转率下与镜像的有限交集。 |
| [从中心出发的斜率](../ShootingFaces/README.zh.md) | 固定启动区间上控制解的大小，证明初始斜率区间两端有相反的增长方向。 |
| [指定弧长上的出发条件](../ShootingDeparture/README.zh.md) | 用两个指数权重控制旋转误差，证明出发参数存在，并允许同时求解其他方程。 |
| [出发段趋于直径](../OutgoingDiameter/README.zh.md) | 给出初始斜率、转角和位置误差，排除提前回返并证明应力的一致极限。 |
| [唯一入射轨迹与负横向系数](../UniversalOffset/README.zh.md) | 放大后整列收敛，用差分不等式证明唯一性，横向系数严格为负且与截面无关。 |
| [回返段的增长和累计误差](../StressMatching/README.zh.md) | 在变换后的位置上计算横向漂移，给出不依赖区间长度的误差界。 |
| [回返抛物线与应力下界](../ReturningStress/README.zh.md) | 证明整个慢时间区间上的一致极限，在任一内部终点以前排除应力消失。 |
| [相位和横向漂移](../ClosingFaces/README.zh.md) | 计算回返段的漂移极限，确定三个终端条件的符号和几何含义。 |
| [闭合旋转解的存在性](../RotatingExistence/README.zh.md) | 每个充分大的相位编号都有中心拐点回返，得到任意小正旋转系数的零转数原始闭解。 |
| [旋转首项和中心交角](../SharpRotation/README.zh.md) | 任意选择射击根都给出相同的长度、应力与旋转极限，两条中心切线趋于正交。 |
| [无穷多个相似类](../InfiniteFamily/README.zh.md) | 每条曲线恰好两次经过中心。任意两个不同成员在相似变换下至多有有限个公共点。 |
| [拐点的精确计数](../InflectionCount/README.zh.md) | 回返段内部恰有 n 个单纯拐点。给定出发段正性，整个周期恰有 2(n+1) 个。 |
| [出发段的线性比较解](../SlopeComparison/README.zh.md) | 一次分部积分证明线性解恒正，直接估计真实射击解的斜率误差。 |
| [紧区间上的出发正性](../CompactDeparture/README.zh.md) | 确定初始斜率的正首项，证明缩放后的曲率与导数在任意固定区间上一致收敛。 |
| [每个充分大的偶数](../EvenRotations/README.zh.md) | 完成整个出发段正性，合并首次回返、精确计数和全部首项极限。 |
| [文稿归一化与反射](../UnitRotations/README.zh.md) | 将构造化为单位生成元，两个旋转方向的曲线互为镜像，拐点数以及全部首项公式一并转移。 |
| [总定理与实际法向流](../RotatingExpanders/README.zh.md) | 给出两个旋转方向的纯法向演化。不同拐点数对应的图像在任意相似变换下至多有有限个交点。 |

## 长度的下一项

同一族解还达到[任意闭合周期的最优对数下界](../SharpLength/README.zh.md)。可以同时指定旋转方向和任意充分大的偶数拐点数。

## 核验边界

构造先取膨胀系数为 1、旋转系数为正，再作缩放和镜像，得到单位生成元与两种旋转方向。[横向符号](../../SolitonClassification/IncomingSign.lean)和出发段正性均有解析证明。主定理不使用数值包围。它没有断言相同拐点数只对应一个相似类，也没有断言所有高应力解都来自这一族。
