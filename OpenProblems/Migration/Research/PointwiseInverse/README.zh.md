# 实值法向方程的逐点还原

[`Answer.pointwise`](../../Migration/Carrier/CellFourier/PointwiseInverse.lean) 将[移动周期单元的系数右逆](../MovingCellInverse/README.zh.md)带回物理位置。对任一加权绝对可和的连续右端 $f$、任一时刻 $\tau$ 和位置 $x$，还原出的实值微分表达式等于

$$
\operatorname{Re}\sum_{q\in\mathbb Z} f_q(\tau)\exp(iqx/n).
$$

对两个水平分量分别取实部，再组成平面向量。这样允许以复系数求解，且不需要选取互为共轭的频率分组或谱基。

## 四个等式

- [`plane_mult`](../../Migration/Carrier/CellFourier/PhysicalEvaluation.lean) 把慢变量的卷积还原为实际时空位置的矩阵乘法。
- [`horizontal_real`](../../Migration/Carrier/CellFourier/RealHorizontal.lean) 把两个平移轮廓还原成法向投影，得到水平主项。
- [`vertical_real`](../../Migration/Carrier/CellFourier/RealJacobi.lean) 逐频率验证四阶 Jacobi 算子的散度项，恢复 $V_\tau+|Z|^{-4}JV$，其中一阶导数项的系数为 $5kk'$。
- [`sum_pairing`](../../Migration/Carrier/CellFourier/ColumnPairing.lean) 和 `correction_real` 证明 24 个实分量恰好重组为原微分的四组余项。

`variation_formula` 验证用实际导数代入这个表达式时，所得公式与原始 [`Remainders.value`](../../Migration/Carrier/PhysicalLinearization.lean) 一致。此处以傅里叶乘子给出各阶导数的候选值。空间和时间的可微性需要另行验证。

## 接续证明

[线性方程的周期函数解](../InteriorResponse/README.zh.md)从积分恒等式和一致收敛证明导数存在，在线性方程中逐点代回。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.CellFourier.PointwiseInverseAudit`。本组 6 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 581 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/CellFourier/PointwiseInverseAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.CellFourier` 中 338 个声明，其中 228 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
