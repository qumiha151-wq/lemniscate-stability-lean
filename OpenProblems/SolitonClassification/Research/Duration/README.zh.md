# 穿越时间、相位积分与弯曲能量

[实际曲线的极限](../../SolitonClassification/Limits/PeriodicMoments.lean) · [区间求和公式](../../SolitonClassification/Limits/MomentSeries.lean) · [直径拼接](../Chain/README.zh.md) · [长度差与能量上界](../Deficit/README.zh.md) · [核验记录](verification.json)

在直径型极限里，从应力为零的时刻 $s$ 到另一个应力为零的时刻 $t\ge s$，以穿越中点 $c\in(s,t]$ 逐次计数。取 $r_c=\sqrt{|W(c)|}$，记 $M_j=\sum_c r_c^j$。设

$$
\mathcal C=\{x:Y(x)=W(x)=0\},\qquad
H(x)=\sqrt{|Y(x)|^2+3\gamma |W(x)|}.
$$

以下三个公式对任意这样的区间成立，允许无限次穿越。对所有正整数 $j$，$M_j$ 都收敛。

| 量 | 公式 |
| --- | --- |
| 区间时长 | $t-s=\mathrm{meas}((s,t]\cap\mathcal C)+2M_1/\omega+\mathrm{Var}_{[s,t]}(H)$ |
| 相位积分 | $\int_s^t\sqrt{\lVert W(x)\rVert}\,dx=\pi M_2/(2\omega)$ |
| 归一化弯曲能量 | $\gamma\int_s^t\lVert W(x)\rVert\,dx=4D M_3/3$ |

这里 $D=3\omega$，$\omega^2=\gamma/3$。第二行给出相位的积分。要把它转换成原曲线的拐点个数，还需要控制有限应力下的计数误差。

## 如何应用到实际周期

若实际闭曲线已在[高应力缩放](../Limits/README.zh.md)下收敛到直径型极限，且 $L_n/A_n\to l<\infty$，则 $l>0$。取经过最大应力点的穿越段的左端点为 $s$，并取 $t=s+l$。此时原曲线的 $E_n/A_n^3$ 趋于第三行的值。这里 $E_n=\tfrac12\int k_n^2\,ds$。

[只要求应力大小有周期](../../SolitonClassification/Limits/ScalarPeriod.lean)也可得到以上积分公式。若缩放周期收敛到有限数，直径型极限下该数[严格为正](../../SolitonClassification/Limits/SupportLimit.lean)。`Convergence.measured_moments` 给出从标记点起算的实际能量积分的极限。

## 证明要点

- [总变差等于导数绝对值的积分](../../SolitonClassification/Limits/VariationIntegral.lean)对任意实值 Lipschitz 函数成立。上界对任意分割逐段积分。下界利用累积变差加上或减去原函数均为单调函数。
- 在 $\mathcal C$ 上，位置、应力和半径的导数[几乎处处为零](../../SolitonClassification/Limits/ResidualVelocity.lean)。半径在穿越内保持不变，在径向连接段的导数绝对值为 1。[端点至多可数](../../SolitonClassification/Limits/Interfaces.lean)，所以[总变差精确等于径向连接总时间](../../SolitonClassification/Limits/RadialDuration.lean)。
- 两个截点之间的非零应力部分是[完整穿越段的不交并](../../SolitonClassification/Limits/CompleteSpans.lean)。在每段上用[半圆面积](../../SolitonClassification/Limits/PassagePhase.lean)求相位积分，用[抛物线的原函数](../../SolitonClassification/Limits/PassageBending.lean)求能量。[积分可数可加](../../SolitonClassification/Limits/TraversalIntegral.lean)，无须额外假定穿越次数有限。

## 复核

在 [SolitonClassification](../../) 下运行 `lake build SolitonClassification.Limits.DurationAudit`。本轮 16 个新模块经 Lean 4.33.1 编译，无警告。依赖图含 296 个模块，已有依赖按哈希复用。[公理核查](../../SolitonClassification/Limits/DurationAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits` 中 790 个声明，其中 616 个定理。只允许 `propext`、`Classical.choice` 和 `Quot.sound`。
