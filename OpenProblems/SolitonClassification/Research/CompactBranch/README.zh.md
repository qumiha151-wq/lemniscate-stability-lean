# 整个紧区间上的反射解族

[`on_interval`](../../SolitonClassification/Reflection/CompactInterval.lean) 处理[文稿](../HighStress/EllipticLimits.tex)第 6 节的统一性。对任意 $0<l\le r<1$，用**同一个选择规则**定义反射解。在 $[l,r]$ 上，每个充分大的 $j$ 都给出光滑依赖于轴比参数 $t$ 的射击高度、五个状态量的初始弧段以及转角 $\alpha_j(t)$。

- [实际曲线的最小支撑周期](../../SolitonClassification/Reflection/SupportArcs.lean)有 $2j$ 个简单拐点，其有符号曲率积分等于 $\alpha_j(t)$。这不要求曲线闭合。若 $\alpha_j(t)/(2\pi)=m/n$ 是正的既约分数，`FamilyOn.first` 给出首次闭合。
- 对每个固定整数 $k\ge0$，在整个区间上有

$$
\partial_t^k\left[j^2\left(\frac{\alpha_j(t)}{\pi}-1\right)\right]
\longrightarrow F^{(k)}(t)
$$

一致成立。[同一结论](../../SolitonClassification/Reflection/SmoothBranchLimits.lean)还适用于射击高度和五分量弧段，弧段采用连续函数空间的一致范数。这里对轴比求导，未对振荡中的弧长参数求导。

由二阶收敛还能证明[实际转角方程的精确根数](../FiniteAngles/README.zh.md)。

## 如何确定同一条解

用 $H_0(t)=\pi(1+t^2)/(4\omega_0)$ 表示极限射击高度。令 $E_j(t,H)$ 为第一次反射条件的端点横坐标。[统一分离估计](../../SolitonClassification/Reflection/UniformSeparation.lean)给出一个 $\rho>0$，对全区间和所有充分大的 $j$ 同时成立。只要 $H_1,H_2$ 与 $H_0(t)$ 的距离均小于 $\rho$，就有

$$
|E_j(t,H_1)-E_j(t,H_2)|\ge\rho|H_1-H_2|.
$$

因此在这段高度范围内恰有一个根。选取离极限高度最近的根，再用常微分方程的初值唯一性，[不同局部解在重叠处相等](../../SolitonClassification/Reflection/ChartEquality.lean)。唯一性限于指定的反射条件和高度范围。

## 为什么能对任意固定阶求导

把大整数及其极限点放在同一个紧空间中，局部转角展开来自到连续函数空间的光滑映射。[求导后仍能逐点取值](../../SolitonClassification/Reflection/SmoothLimits.lean)，归纳后由[紧性](../../SolitonClassification/Reflection/EveryDerivative.lean)得到全区间一致收敛。所需的起始下标可以依赖于区间、导数阶数和误差要求。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Reflection.CompactBranchAudit`。本组 13 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1230 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Reflection/CompactBranchAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Selected.Family.Reflection.Series` 中 92 个声明，其中 60 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
