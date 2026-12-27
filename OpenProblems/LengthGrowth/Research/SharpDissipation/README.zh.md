# 应力正则性和局部耗散下界

[原稿式 (10)](../LongChords/MacroscopicPhase.md) · [共同例外集](../SimultaneousTests/README.zh.md) · [最终定理](../../LengthGrowth/LongChords/SharpDissipation.lean)

设 $W=(W_1,W_2)$、$S=|W|$、$\xi=W/S$ 和 $g_*=m/(bS)$。在有正时钟速度 $\alpha$ 的几乎每个时刻，`Gradient.dissipation` 同时给出两个应力分量的绝对连续性、导数平方可积性及全部非负连续测试 $Q$ 的下界
$$
\alpha\int_0^1 \frac{Q}{g_*}
 \left(\frac32 |S_y|^2+3 S^2|\xi_y|^2\right)dy
 \le \nu_t(Q).
$$
直接调用极坐标形式用 `Sharp.polar_bound`。保留应力分量的形式用 `Sharp.bound`。这里的 $\nu_t$ 是由有限频率损失取极限得到的正线性泛函。

## 证明步骤

1. [`StressPairing`](../../LengthGrowth/LongChords/StressPairing.lean) 在 $L^2$ 中处理光滑测试的配对，证明表示唯一性所需的积分恒等式。
2. [`StressRegularity`](../../LengthGrowth/LongChords/StressRegularity.lean) 在对偶不等式中对任一坐标的测试乘以实参数。由此得到分布导数对 $L^2$ 范数的有界性，再由 Riesz 表示和原函数确定连续应力的导数。
3. [`OptimalTests`](../../LengthGrowth/LongChords/OptimalTests.lean) 沿 $\xi,J\xi$ 两个方向配方。最优向量的两个坐标为 $3(W_y\cdot\xi)/(2g_*)$ 和 $3(W_y\cdot J\xi)/g_*$。平方误差估计保证可以用光滑测试逼近它。对非负连续权重另作保正的一致逼近。
4. [`SharpDissipation`](../../LengthGrowth/LongChords/SharpDissipation.lean) 在 $S>0$ 上求导，证明两个投影的平方几乎处处恰为 $|S_y|^2$ 和 $S^2|\xi_y|^2$，再应用前一步已经统一的时间例外集。

本结论只在 $\alpha>0$ 上识别应力导数。停钟时刻的输运由式 (11) 和后续相位论证另行处理。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.SharpDissipationAudit`。本组 5 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 281 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/SharpDissipationAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords` 中 3434 个声明，其中 2408 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
