# 多参数射击的介值定理

设 $F$ 是有限维长方体 $[a,b]$ 上的连续向量场。若每个分量 $F_i$ 在面 $x_i=a_i$ 上非正、在面 $x_i=b_i$ 上非负，则长方体中存在 $F(x)=0$ 的点。

[`miranda`](../../SolitonClassification/Ray/BoxMiranda.lean) 给出上述 Poincaré–Miranda 定理，允许边界上的零值及退化区间。证明只使用 mathlib 和本目录中的网格论证。

## 用于分步射击的版本

[`ordered_miranda`](../../SolitonClassification/Ray/OrderedMiranda.lean) 允许给每个方程指定一个自然数作为顺序。检查某个方程的两个面时，只需考虑排在它前面的方程都为零的点。同一顺序的方程可以同时处理。

例如，先用第一个方程控制长径向段的末端，再检查转角、振荡相位和切向支撑。这个定理本身不提供曲线方程所需的边界符号。

## 证明

1. 把每个分量的符号标在网格顶点上，边界零点可按所在面赋值。
2. [两次取边界的结果为零](../../SolitonClassification/Ray/DoubleBoundary.lean)。对小格子按模二求和，[内部公共面抵消](../../SolitonClassification/Ray/GridBoundary.lean)，[外边界给出奇数](../../SolitonClassification/Ray/GridDegree.lean)。
3. 若某一分量在小格子的所有顶点上标号相同，[该格的计数为零](../../SolitonClassification/Ray/CellParity.lean)。所以[有一个格子](../../SolitonClassification/Ray/MulticolorCell.lean)让每个分量都出现两种标号。
4. 一致连续性给出[任意精度的近似零点](../../SolitonClassification/Ray/SmallCube.lean)，紧致性给出[共同零点](../../SolitonClassification/Ray/CubeMiranda.lean)。对 $x-F(x)$ 逐坐标投影回长方体，再按顺序归纳，即得分步版本。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Ray.CubicalMirandaAudit`。本组 16 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 16 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Ray/CubicalMirandaAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Ray` 中 116 个声明，其中 81 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
