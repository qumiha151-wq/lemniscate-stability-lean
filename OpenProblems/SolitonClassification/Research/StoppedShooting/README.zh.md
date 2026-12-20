# 保留首次触边条件的多参数射击

[`Window.shooting`](../../SolitonClassification/Ray/StoppedMiranda.lean) 处理一个先要留在指定范围、到达终点后才检验其他方程的射击问题。

参数 $x$ 取遍有限维长方体。考察连续函数 $u(x,t)$，起点 $a$ 固定，终点 $R(x)$ 随参数连续变化。设初值满足 $|u(x,a)|<B$。沿轨道首次达到 $|u|=B$ 时停下，若没有提前触边就走到 $R(x)$。

1. 在每个可能的提前触边点，要求 $u^2$ 的时间导数为正。
2. 取 $|q|<B$。在主参数的下、上两个面上，要求停止时的 $u$ 分别不大于、不小于 $q$。
3. 只对全程 $|u|\le B$ 且 $u(x,R(x))=q$ 的参数，要求其余方程连续，在相应的面上分别非正、非负。

则存在一组参数满足全部方程，而且在终点之前没有触边。该定理不要求先证明主射击参数作为其他参数的函数具有唯一性。

## 证明入口

- [存在停止点](../../SolitonClassification/Ray/FirstContact.lean)和[停止时刻的唯一性](../../SolitonClassification/Ray/StrictExit.lean)分别使用连续性与向外的严格导数条件。
- [停止点组成紧集](../../SolitonClassification/Ray/ContactGraph.lean)，投影得到[两个闭的符号集合](../../SolitonClassification/Ray/StoppingSets.lean)。它们的公共部分只可能对应走完整段且终值等于 $q$ 的轨道。
- 用[闭集距离](../../SolitonClassification/Ray/ClosedFaceDistance.lean)把符号条件转换为连续函数。[`slice_miranda`](../../SolitonClassification/Ray/SliceMiranda.lean) 将[长方体介值定理](../CubicalMiranda/README.zh.md)用于这个闭集。

这是直径极限构造中的存在性工具。应用于自由弹性流时还需验证对应的微分不等式、相位和边界符号。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Ray.StoppedShootingAudit`。本组 9 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 24 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Ray/StoppedShootingAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Ray` 中 170 个声明，其中 121 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
