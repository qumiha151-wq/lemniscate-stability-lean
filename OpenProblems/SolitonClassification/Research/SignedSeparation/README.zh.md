# 相反相位的实际位置差

设 $H=A^2\to\infty$。闭合轨道从振子零点附近的极限最大应力截面出发。取长段返回 $G$，使两次返回恰好多走一个完整的波。取样位置还可以一起前移任意一段整波，只需该段的慢时间有有限极限。记前移后再走半波和前移后施行 $G$ 所得的归一化位置分别为 $X_H,Y_H$，比较时扣除返回角。

[`Series.signed_separation`](../../SolitonClassification/Sheets/SeparationTheorem.lean) 证明 $H^2(X_H-Y_H)$ 有有限复极限。若取样处应力角趋于 $\psi$，那么任意 $\alpha_H\to\psi$ 都满足

$$H^2\operatorname{Re}\big(e^{-i\alpha_H}(X_H-Y_H)\big)\longrightarrow
\frac{\pi y\,v(0)}{3w\sqrt{w}}\ne0.$$

这里 $w,y$ 在前移后的极限椭圆上取值，$v(0)$ 是起始零点的有符号速度。[`Opening.separates`](../../SolitonClassification/Sheets/ActualOpening.lean) 因而排除了这两个零点在大参数下重合。附近其他相位的交点还要单独计数。

## 证明

1. [轨道的二阶比较](../OppositeWaves/README.zh.md) 给出两个短段的响应差。
2. [位置的导数](../../SolitonClassification/Sheets/ProbeSpeed.lean)把短段响应投影到共同应力方向。[端点求导](../../SolitonClassification/Sheets/ProbeEndpoint.lean)联结实际位置和[半波边界项](../WaveBoundary/README.zh.md)。
3. [`Windows.opening`](../../SolitonClassification/Sheets/ProjectedGap.lean)允许投影方向随取样点移动。最后把短段和长段应用到同一条闭合轨道。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Sheets.SignedSeparationAudit`。本组 17 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1512 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Sheets/SignedSeparationAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Selected.Family.Sheets` 中 441 个声明，其中 306 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
