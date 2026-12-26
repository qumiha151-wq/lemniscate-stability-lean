# 穷尽性与固定窗口内的唯一性

[分类索引](../NearMinimum/README.zh.md) · [反射对应](../../SolitonClassification/NearMinimum/OrientedCode.lean) · [代表曲线](../../SolitonClassification/NearMinimum/IndexedProfiles.lean) · [序列与固定窗口](../../SolitonClassification/NearMinimum/Exhaustion.lean)

用上一节的[共同截面](../WaveRepresentatives/README.zh.md)读出两侧符号 $\sigma,\tau$ 和振荡段零点数 $n$。以下陈述使用单位生成元 $a^2+b^2=1$。

- `Families.classification` 给出序列结论。若 $A\to\infty$ 且 $L-\Lambda_*A\to0$，则从某项起，每条曲线都与读数对应的代表有相同的最小正周期，生成元相同，平移弧长起点并绕中心旋转后，位置与切向量逐点相等。
- `Families.window` 给出固定窗口结论。对任意预先选定的整数下限，存在 $\eta>0$ 和 $A_0$，使得 $A\ge A_0$ 且 $L-\Lambda_* A\le\eta$ 的所有周期都有上述分类，标签至少为该下限。
- `Families.rigid` 表明窗口内两个具有同一带符号读数的周期全等。反射使两个符号同时取反并保持计数。旋转族两种取向互为镜像，纯膨胀族取定正转角后也只需一个代表。

证明把待分类序列和按同一整数序列选取的已构造曲线放到[同一组符号和计数](../SignedUniqueness/README.zh.md)中比较。整数必须趋于无穷，因此代表曲线也满足绝对误差条件。首次截面的唯一性保证取子序列后读数不变。最后由最小周期的双向比较得到周期相等。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.NearMinimum.ExhaustionAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1672 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/NearMinimum/ExhaustionAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.NearMinimum` 中 3385 个声明，其中 2366 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
