# 从一个反射弧段到全实轴解

[全局反射定理](../../SolitonClassification/Reflection/GlobalReflections.lean)将[端点求根](../TurnSelection/README.zh.md)得到的弧段延拓到整个实轴。以归一化相位 $s$ 为参数，弧段的两个端点是 $0$ 和 $1$。延拓后的 $x,y,w$ 和时间换算因子以 $2$ 为周期，方向角满足

$$
\psi(s+2)=\psi(s)+\alpha_j,\qquad \alpha_j=2\psi(1).
$$

## 两个应用

- 在选定轴比 $t_*$ 附近得到精确的 $\alpha_j=\pi$。
- 对 $d_{\min}<d<F(1)$，令 $m_j=\lfloor j^2/(2|d|)\rfloor$，$q_j=2m_j+1$。两族解的极限轴比不同，转角均为 $2\pi m_j/q_j$。这里 $q_j$ 是距离 $j^2/|d|$ 最近的正奇数之一，且 $\gcd(m_j,q_j)=1$。见[取整误差](../../SolitonClassification/Reflection/OddApproximation.lean)、[目标序列](../../SolitonClassification/Reflection/RationalTargets.lean)和[既约角度](../../SolitonClassification/Reflection/ClosingAngles.lean)。

两种情形都适用于每个充分大的整数 $j$。对应的尺度 $R=\varepsilon^{-1/2}$ 趋于无穷。

## 接缝为什么仍满足方程

[带增量的反射延拓](../../SolitonClassification/Reflection/ReflectionLift.lean)只使用两个端点的值。$x$ 作奇反射，$y,w$ 作偶反射，$\psi$ 作带周期增量的奇反射。[振子及向量场的对称性](../../SolitonClassification/Reflection/ReversalSigns.lean)使左右导数在接缝处相等。用[单侧导数拼接](../../SolitonClassification/Reflection/OneSidedJoin.lean)和[平移](../../SolitonClassification/Reflection/PeriodicJoin.lean)，得到每一点的[精确相位方程](../../SolitonClassification/Reflection/ReflectedEquation.lean)。时间换算的分母处处严格为正。

[恢复闭合曲线](../PhysicalReturns/README.zh.md)进一步给出纯膨胀子方程、转数和拐点数。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Reflection.GlobalReflectionAudit`。本组 16 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 887 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Reflection/GlobalReflectionAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Selected.Family.Reflection` 中 560 个声明，其中 424 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
