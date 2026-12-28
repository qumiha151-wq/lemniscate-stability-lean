# 式（19）与严格下降

[原稿第 6 节](../LongChords/PhaseThroughZeros.md) · [系数与几何表达](../../LengthGrowth/LongChords/ZeroCoefficients.lean) · [定量不等式](../../LengthGrowth/LongChords/ZeroQuantitative.lean) · [严格性](../../LengthGrowth/LongChords/ZeroStrict.lean)

`Cap.gap_formula` 合并正则速度和穿越损失。写 $G=G_{k_0}(1/S)$，`Cap.geometric` 把径向项和横向项分别写成 $\tfrac32 k_0^2G^3S_y^2$ 和 $3 k_0G^2S^2|\xi_y|^2$。两者共同乘以 $\alpha/g_*$，其中 $g_*=m/(bS)$。

`Cap.quantitative` 给出任意时钟区间上的式（19）。`Cap.strict_capped` 说明若两端对应的物理时间不同，则截断相位严格下降。否则活动切片上的应力导数几乎处处为零，绝对连续性迫使应力为常数。零集估计和位置的周期性排除了这种情形。严格性仅对 $k_0>0$ 断言。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.ZeroStrictAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 446 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/ZeroStrictAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords.Recovery.Material.Zero` 中 2029 个声明，其中 1579 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
