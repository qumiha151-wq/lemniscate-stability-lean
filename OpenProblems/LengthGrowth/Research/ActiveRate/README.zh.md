# 正速度时刻的两次极限

[验收项 L1](../../../Completion.zh.md) · [原稿式 (12)–(13)](../LongChords/MacroscopicPhase.md) · [切向量及力的配对](../WeakPairing/README.zh.md)

在物理时间导数为正的切片上，先令弦长参数 $h$ 趋零，再令正则化参数 $\kappa$ 趋零。相位中使用周期权函数 $\chi$。

- [弦梯度的差分](../../LengthGrowth/LongChords/ChordGradient.lean)把正则化梯度的差写成弦向量两分量之差的线性组合。系数在非退化的切向量附近连续。
- [二次估计](../../LengthGrowth/LongChords/VariationBounds.lean)控制差分的平方积分，并把它与实际力配对。[力项极限](../../LengthGrowth/LongChords/ForceLimits.lean)使用局部耗散给出的界，处理时间速度很小的切片。
- [`moving_limit` 和 `moving_end`](../../LengthGrowth/LongChords/ActiveTransport.lean)分别给出两次极限。弦长趋零时，配对中的损失测度保留，正则化去除后平均修正项消失。
- [`moving_budget` 和 `moving_final`](../../LengthGrowth/LongChords/ActiveRate.lean)给出时间积分所需的支配界。第一步允许依赖固定的 $\kappa$，第二步在 $0<\kappa\le 1$ 上一致。

上述结论处理正速度切片。停钟切片的估计见[停钟输运](../StoppedTransport/README.zh.md)。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.ActiveRateAudit`。本组 6 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 319 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/ActiveRateAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords` 中 4357 个声明，其中 3135 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
