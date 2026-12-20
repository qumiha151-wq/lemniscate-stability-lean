# 用最小应力区分两类支撑周期

令 $H$ 为最大应力，$m$ 为最小应力与最大应力之比，$t_*\in(0,1)$ 为[轴比方程](../Oscillator/README.zh.md)的唯一解。对于非圆闭合自相似曲线，考虑以 $\sqrt H$ 为单位的支撑周期 $u$。周期内曲率、曲率导数和位置在切法标架中的两个分量都重复。$u$ 可以是最小周期的整数倍。下文“双拐点”指**存在**恰含两个拐点的支撑周期，并非整条曲线只有两个拐点。

## 如何判别

假定周期内总转角 $\alpha\in\pi\mathbb Z$，并且 $u\le B$ 或 $|\alpha|\le B$。整条闭曲线自动满足转角条件。固定 $B$ 后，只要 $H$ 充分大，令

$$
h_*=\frac{1+t_*^2}{2}.
$$

| 支撑周期类型 | 可直接检查的条件 | 当 $H\to\infty$ |
|---|---|---|
| 双拐点 | $m>h_*$ | $m\to1$，旋转系数严格为零 |
| 其余 | $m<h_*$ | 若 $m\ge\delta>0$，则 $\sqrt m\to t_*$ |

[严格分离](../../SolitonClassification/Limits/Separation.lean)本身无需假设应力下界。第二行去掉正下界后，$m$ 的任一收敛子列的极限只可能为 $0$ 或 $t_*^2$，见 [`axis_or_zero`](../../SolitonClassification/Limits/ObservableRatio.lean)。[整条曲线的判据](../../SolitonClassification/Limits/ClosedAxes.lean)还表明，在上述有界条件和正下界下，旋转系数非零的序列也必须选择 $t_*$。

## 证明如何排除圆形极限

1. [非圆极限的积分公式](../Eccentric/README.zh.md)已将非退化极限的轴比限制在 $1$ 和 $t_*$。在圆形处，该积分本身无法排除多次振荡。
2. 在实际轨道上用[快速相位作时钟](../../SolitonClassification/Limits/MarkedClock.lean)。把起点向前移动一次振荡，[相位采样](../../SolitonClassification/Limits/PhaseOrigins.lean)不变。校正量的变换只涉及总转角的两倍，[每个支撑周期两端的值相等](../../SolitonClassification/Limits/PotentialPeriod.lean)。
3. [积分换元](../../SolitonClassification/Limits/PotentialTransport.lean)和[两个起点上的基本定理](../../SolitonClassification/Limits/BothSections.lean)同时给出两条零积分条件。结合[旋转误差趋零](../../SolitonClassification/Limits/SmallDefects.lean)和[相邻振荡判据](../Response/README.zh.md)，得到[圆形极限必然最终双拐点](../../SolitonClassification/Limits/CircleRigidity.lean)。
4. [`circular_iff` 和 `selected_ratio`](../../SolitonClassification/Limits/SelectedRatio.lean)给出极限分类。[统一估计](../../SolitonClassification/Limits/UniformAxes.lean)通过反证取收敛子列，容许不同曲线取不同周期。

这里给出了存在此类闭合解时必须满足的条件。构造趋于选定椭圆的闭合解族仍需另证。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Limits.AxisChoiceAudit`。本组 20 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 754 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Limits/AxisChoiceAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits` 中 4476 个声明，其中 3435 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
