# 相位的局部守恒

[验收项 L2](../../../Completion.zh.md) · [原稿式 (7)–(8)](../LongChords/PhaseCoordinates.md) · [相位不增](../MacroscopicPhase/README.zh.md)

在新时钟上记 $I=\{s:0<t(s)<T\}$。对内部任意闭区间 $[a,b]\subset I$ 和任意周期 $C^1$ 空间测试函数 $\chi$，[`conservation`](../../LengthGrowth/LongChords/PhaseConservation.lean) 给出
$$
 \int \chi(n(b)-n(a))\,dy=-\int_a^b\int\chi_y(qn+J)\,dy\,ds .
$$
这里 $n=\sqrt{m|X_y|}$，$q=H/m$。输运项通过损失泛函作用在空间原函数上的值来计算。$J=W\cdot R/(2\sqrt S)$ 在正速度切片上使用，在停钟时取零。

- [`drift_zero` 和 `no_deficit`](../../LengthGrowth/LongChords/InteriorDeficit.lean) 用内部相位恒定证明式 (13) 的非正项几乎处处为零。在物理时间前进的部分，式 (10) 对全部连续空间测试同时取等号。此步允许停钟集有正测度。
- [`upper_phase` 和 `conservation`](../../LengthGrowth/LongChords/PhaseConservation.lean) 对 $\chi$ 和 $-\chi$ 分别加常数使其非负。因相位总量恒定，两次测试给出同一个等式的两侧。
- [`current_total` 和 `mean_int`](../../LengthGrowth/LongChords/PhaseTranslation.lean) 验证构造相位原函数所需的空间平均。正速度时 $J=-3\alpha b_{\rm orb}\,\partial_y(S^{5/2})/(5m)$，其中 $b_{\rm orb}$ 为振子平均值。周期性使 $J$ 的积分为零，因此只需积分输运项的均值来确定平移量。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.PhaseTranslationAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 329 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/PhaseTranslationAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords` 中 4527 个声明，其中 3275 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
