# 随时间变化的积分权重

[`Gauge.Strip.moment_rule`](../../LengthGrowth/TwoEnds/ArmMomentRule.lean) 允许在每条参考臂上对依赖时间与位置的权重求导。令 $L$ 为参考长度，$u=x/L$，$h(t,u)=H(t,L(t)u)$，$q$ 为其时间弱导数。对权重 $A$ 有

$$
 \frac{d}{dt}\int_0^1 A h\,du
   =\int_0^1(A_t h+A q)\,du .
$$

等式在正时间的分布意义下成立，左侧积分连续。权重及其时间导数须联合连续，正时间处权重为 $C^1$。权重在空间端点可以非零。

## 三个环节

1. [去权与补回剖面](../../LengthGrowth/TwoEnds/WeakRows.lean)后，[固定区间变换](../../LengthGrowth/TwoEnds/WeakScale.lean)只用空间一阶导数。[实际曲率](../../LengthGrowth/TwoEnds/ArmRescale.lean)的时间导数为 $q=H_t+L' u H_x$，右侧在 $x=L u$ 处读取。
2. [积分控制](../../LengthGrowth/TwoEnds/IntegralEnvelope.lean)和[臂上的估计](../../LengthGrowth/TwoEnds/ArmEnvelope.lean)为 $\int_0^1 |q|\,du$ 提供局部可积的时间上界。
3. 先用[内部测试函数](../../LengthGrowth/TwoEnds/MovingTest.lean)，再[撤去空间截断](../../LengthGrowth/TwoEnds/FullTest.lean)，得到[一般积分公式](../../LengthGrowth/TwoEnds/WeightedMoment.lean)。

这一公式可以将两侧的读数相加。取权重为整段归一化坐标的余弦乘其有向雅可比，就能同时处理中心位置和两端长度的变化。

## 接续证明

[统一坐标的余弦权重](../CosineGrid/README.zh.md)把权重的时间导数写成空间导数。

## 复核

在 [LengthGrowth](../../) 运行 `lake build LengthGrowth.TwoEnds.ArmMomentsAudit`。本组 10 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1085 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/TwoEnds/ArmMomentsAudit.lean)覆盖本次导入的 `LengthGrowth.TwoEnds` 中 3205 个声明，其中 2240 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
