# 固定能量上界下的旋转参数谱

[原稿](../../Pitch/EnergyCappedPitchSpectrum.txt) · [谱的紧性](../../SolitonClassification/PitchSet/PitchCompact.lean) · [解析曲线族](../../SolitonClassification/PitchSet/PitchSpectrum.lean) · [单一分支的有限性](../BranchCost/README.zh.md)

取膨胀系数为 1。允许任意完整闭合周期、浸入和多重覆盖。对同一周期要求 $EL\le B$，其中 $E=\frac12\int k^2$。Lean 的 `bendingAction` 等于 $2EL$。`spectrum B` 排除圆，允许旋转参数为零。`rotating B` 再去掉零。

| 原稿的结论 | `ClosedSimilarity.Preparation.PitchSet` 中的入口 |
| --- | --- |
| 实际曲线与有限维数据的参数谱相同 | `spectrum_eq` |
| 含零的谱是有限个紧区间之并，退化区间给出点 | `compact`、`closed_intervals` |
| 旋转谱去掉零，在非零实轴中相对闭 | `punctured` |
| 谱无限时有不含零的开区间，转数恒定，实际闭合曲线族关于旋转参数和归一化弧长联合实解析 | `chart`、`family`、`RealFamily` |
| 对所有能量水平取并，或者可数，或者有上述曲线族 | `all_levels` |

证明用已有的紧性和有限解析分块。取投影非常值的块内一条解析弧，由中值定理找到投影导数非零的点，局部解析求逆就得到所需参数。无须假设所有闭合解都非退化。上述择一结论没有判定哪种情形实际发生。

历史记录 [RotationPitchVerification.json](../../Pitch/RotationPitchVerification.json) 所列的旧文件 `RotationPitch.lean` 现存为 [PeriodicRotationPitch.lean](../../SolitonClassification/PeriodicRotationPitch.lean)，源文件 SHA-256 与原记录一致。当前同名旧路径用于另一条反射论证。

[能量间隙、最小值与零旋转极限](../PitchAttainment/README.zh.md)说明原稿第 2 节后半段的结论。

## 复核

在 [SolitonClassification](../../lakefile.lean) 运行 `lake build SolitonClassification.PitchSet.PitchSpectrumAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 396 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/PitchSet/PitchSpectrumAudit.lean)覆盖本次导入的 `ClosedSimilarity.Preparation.PitchSet` 中 25 个声明，其中 18 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
