# 含转折点的原坐标光滑性

[`original_smooth`](../../Migration/Carrier/TurnDivision/OriginalRegularity.lean)证明，同一个满足 `Seed` 的解，其高度 `y` 和应变 `b` 在全部 `t<0`、全部实角度上对时间与角度联合无穷光滑。这包括所有水平转折点。证明没有把有限阶构造直接当作光滑解。

## 从水平应力恢复度量

在度量角 `x` 下，设 `q=q(t,x)` 为原角度，`A=cos q` 为水平位置，`S=−D sin q` 为水平应力。已知 `A,S` 光滑而 `1/D` 连续。关键恒等式是

`S² (1/D)² = 1−A²`。

[`zero_simple`](../../Migration/Carrier/TurnDivision/OriginalRegularity.lean)表明 `S` 在零点的空间导数不为零。[`reciprocal_smooth`](../../Migration/Carrier/TurnDivision/OriginalRegularity.lean)因此可以约去 `S²`，再利用正性开平方。由 `sin q=−S/D` 得到正弦和余弦都光滑。

## 从圆周函数回到原角度

[`angle_of_pair`](../../Migration/Carrier/TurnDivision/OriginalRegularity.lean)在每一点附近减去该点的角度，再取局部反正弦。连续性保证得到原来的实值角度。这一步保留了整圈绕行的信息，无需选择全局反三角函数分支。

[`grid_smooth`](../../Migration/Carrier/TurnDivision/OriginalRegularity.lean)由带时间参数的逆函数定理恢复正向坐标。最后把位置和度量复合回原坐标，取位置的虚部并使用 `b=(D²−1)/2`。

## 接续证明

[收缩相位和接续普通流](../ActualReference/README.zh.md)把真实修正解接到收缩相位与普通弹性流，单独列出仍需证明的正高度条件。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.TurnDivision.OriginalRegularityAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1133 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/TurnDivision/OriginalRegularityAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.TurnDivision` 中 39 个声明，其中 36 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
