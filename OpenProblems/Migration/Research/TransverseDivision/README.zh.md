# 有时间参数的光滑除法

设 `S(t,x)` 光滑，在零点处有 `Sₓ≠0`。设 `H` 在邻域内连续。[`cancel_square`](../../Migration/Carrier/TurnDivision/TransverseDivision.lean)证明，若 `S²H` 在该点光滑，则 `H` 也在该点光滑。整个论证保留时间参数。

1. [`remove_axis`](../../Migration/Carrier/TurnDivision/TransverseDivision.lean)处理 `S=ξ` 的情况。沿第一坐标积分得到乘积函数的光滑差商。在轴外约去 `ξ`，再用连续性确定轴上原有的值。
2. [`transverse` 和 `cancel_simple`](../../Migration/Carrier/TurnDivision/TransverseDivision.lean)用 `(t,x)↦(S(t,x),t)` 作局部坐标。空间偏导非零保证雅可比可逆。转到这一坐标后应用第一步，再转回原坐标。
3. 连续约去两个相同因子，即得平方版本。只在实际零点需要非退化条件。

这一引理适用于水平应力的零点，因为那里有非零空间斜率。

## 接续证明

[恢复原坐标的联合光滑性](../OriginalRegularity/README.zh.md)由水平位置和应力恢复正度量，再用局部反三角函数和逆函数定理恢复原坐标。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.TurnDivision.TransverseDivisionAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1132 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/TurnDivision/TransverseDivisionAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.TurnDivision` 中 10 个声明，其中 10 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
