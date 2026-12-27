# 极限速度中的力项

[验收项 L1](../../../Completion.zh.md) · [原稿式 (11)](../LongChords/MacroscopicPhase.md) · [有限频率公式](../ProjectedWork/README.zh.md) · [Lean 入口](../../LengthGrowth/LongChords/EffectiveForce.lean)

对任一周期 $C^1$ 测试 $\varphi$ 和任一位置坐标，`Equation.bias_limit` 给出非输运部分的极限。在任意可测的时钟时间集 $E$ 上，它的积分收敛到
$$
\int_E \frac{-3b\,\alpha(t)}{m(t)}
 \int_0^1 \varphi(y) S(y,t)\,\partial_y W(y,t)\,dy\,dt.
$$
这里 $W$ 是相应的应力分量，$S$ 是应力向量的模。由 $g_*=m/(bS)$，这正是原稿中 $R$ 的配对。$\alpha=0$ 时该项为零。该结论未把停钟时的输运项设为零。

## 极限步骤

1. [`ClockPairings`](../../LengthGrowth/LongChords/ClockPairings.lean) 在任意可测时间集上作比较，证明有一致控制时可以通过对角逼近取极限。
2. [`StressWork`](../../LengthGrowth/LongChords/StressWork.lean) 记截断前的应力做功为 $z$。由 $B|z-\max(-B,\min(B,z))|\le z^2$，截断误差乘以时钟速度后至多为 $C/B$。无需假定时钟速度有正下界。
3. [`TimeCoefficients`](../../LengthGrowth/LongChords/TimeCoefficients.lean) 通过有限值函数逼近，允许乘上有界收敛的系数，包括质量倒数。
4. [`EffectiveForce`](../../LengthGrowth/LongChords/EffectiveForce.lean) 对有限频率恒等式中的投影误差应用式 (9) 的相消结论，带 $\epsilon$ 的各项由力积分的统一界消失。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.EffectiveForceAudit`。本组 5 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 290 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/EffectiveForceAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords` 中 3607 个声明，其中 2540 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
