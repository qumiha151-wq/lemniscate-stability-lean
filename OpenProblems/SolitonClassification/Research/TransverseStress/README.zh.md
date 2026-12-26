# 周期支撑上的横向应力

[研究稿](../HighStress/UniformRadius.md) · [余项索引](../Remainders/README.zh.md) · [主定理](../../SolitonClassification/Remainders/TransverseStress.lean)

`circuit_transverse` 证明研究稿公式 (1) 的第二条，写成没有分母的形式。`wedge_frame` 把支撑变量中的表达式还原成位置和应力的行列式。`wedge_bound` 处理慢变量下的同一个量，在应力为零处取零。

证明只用支撑量的周期性。把已有角度校正的系数和截断半径分开选取，使得截断半径的平方乘以系数与小参数成正比。校正后的测试函数在截断面以上严格递减，周期性迫使其极值出现在截断面上。最后去掉校正项，恢复尺度并分别处理两种旋转方向。

1. [截断参数和导数的符号](../../SolitonClassification/Remainders/AngularCutoff.lean)
2. [极值与去校正](../../SolitonClassification/Remainders/TransverseEnvelope.lean)
3. [支撑变量与平面向量](../../SolitonClassification/Remainders/TransverseStress.lean)

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Remainders.TransverseStressAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1595 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Remainders/TransverseStressAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Remainders` 中 262 个声明，其中 212 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
