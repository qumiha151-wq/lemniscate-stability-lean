# 能量间隙、最小值与零旋转极限

[原稿第 2 节末](../../Pitch/EnergyCappedPitchSpectrum.txt) · [旋转参数谱](../PitchSpectrum/README.zh.md) · [间隙](../../SolitonClassification/PitchSet/PitchGap.lean) · [极限和最小值](../../SolitonClassification/PitchSet/PitchLimit.lean)

归一化膨胀系数为 1，取任意完整闭合周期，排除圆。以下入口位于 `ClosedSimilarity.Preparation.PitchSet`。

- `uniform_gap` 对固定 $B$ 给出 $d_B>0$。所有 $EL\le B$、转数为 $m$、旋转参数为 $w$ 的解满足 $EL-2\pi^2m^2-8w^2\ge d_B$。由 [单条曲线的严格不等式](../../SolitonClassification/PeriodicRotationPitch.lean) 在参数极限上取最小值。`turn_same` 保证改变标记不改变转数。
- `fixed_turn_gap` 对固定 $m$ 给出 $d_m>0$，无须给定能量上界。对 $EL\le 2\pi^2m^2+1$ 使用上一条，再把常数和 1 取较小者。
- `minimum` 对每个能实现的非零 $w$ 给出一条使 $EL$ 最小的实际闭合曲线。先用任一实现的能量限制参数集，再与所有实现比较。
- `zero_subsequence` 对一列趋于零的非零旋转参数，在固定能量上界下选取标准化射击数据，得到收敛到非圆、无旋转闭合解的子列。极限仍满足原能量上界。此处沿用[拐点在极限中保留](../../SolitonClassification/Preparation/Limits.lean)的论证。该子列结论与在端点解析的弧分开核验。

[端点处的实根换参数](../RootLifting/README.zh.md)处理解析弧可能出现的高阶相切。

## 复核

在 [SolitonClassification](../../lakefile.lean) 运行 `lake build SolitonClassification.PitchSet.PitchLimitAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 399 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/PitchSet/PitchLimitAudit.lean)覆盖本次导入的 `ClosedSimilarity.Preparation.PitchSet` 中 40 个声明，其中 31 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
