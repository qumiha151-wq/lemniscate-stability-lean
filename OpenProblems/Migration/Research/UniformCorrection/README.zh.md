# 零初值差的非线性修正

[`positive_correction`](../../Migration/Carrier/Corrector/UniformCorrection.lean) 对每个光滑正双周期主系数、时间上界、傅里叶阶数和数据上界 $K$，给出统一的 $\delta>0,H\ge0$。当参考曲线的主系数差至多为 $\delta$，完整向量误差的范数为 $M\le\delta$ 时，可解出零初值的非线性修正 $u$。从零阶到四阶的每个空间导数都满足同一范数界 $HM$。修正后的斜率处处非零。

## 求解过程

[`remove_damping` 和 `weighted_jet`](../../Migration/Carrier/Corrector/DampingWeights.lean) 使用 $u=e^{\mu(t-a)}Tf$，其中 $T$ 是[变系数右逆](../VariableInverse/README.zh.md)。时间导数抵消阻尼项。所有空间导数的差值在乘回指数衰减权重后，恰好是 $T$ 的输出差值的导数。

[`forcing_contracts`](../../Migration/Carrier/Corrector/NonlinearSolve.lean) 对未知右端项 $f$ 使用[非线性差值估计](../NonlinearDifference/README.zh.md)。先选小邻域与阻尼，使四阶和低阶部分各自贡献至多 $1/4$ 的收缩因子。然后缩小允许的参考误差，抵消有限时间内的指数增长。`fixed_equation` 证明所得不动点满足去掉阻尼后的原向量等式。

## 长度项

`penalty_price` 给出从自由方程加上惩罚系数 $\kappa$ 后的误差上界 $M+|\kappa|K^3$。当前定理使用加权傅里叶空间和完全对齐的初始位置。仅知初始位置与斜率接近的情形还需要另一项论证。

## 接续证明

[第一段比较的精确演化](../FirstComparison/README.zh.md)对已构造的长轨道应用零初值修正，证明法向方程和十阶空间误差。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Corrector.UniformCorrectionAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 782 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Corrector/UniformCorrectionAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Corrector` 中 213 个声明，其中 119 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
