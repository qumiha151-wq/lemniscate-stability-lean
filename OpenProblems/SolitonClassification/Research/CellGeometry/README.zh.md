# 每个半波中的候选交点

令 $P$ 为振子周期，$\gamma$ 为 $M^2$ 的平均值，$M$ 为零点处上升的归一化振子。这里 $M$ 表示函数，文稿中计数用的波数另记。取 $a\in[-P/4,P/4]$，允许第二个参数 $b$ 取任意实数。记

$$L(s)=\int_0^s M(t)^2\,dt,\qquad \lambda(a)=\tfrac12+\frac{2L(a)}{P\gamma}.$$

相差 $r$ 个波时，极限位置重合等价于求解 $M(b)=M(a)$ 和 $L(b)+rP\gamma=L(a)$。

* 若 $r=0$，[`match_zero`](../../SolitonClassification/Sheets/CellMatching.lean) 给出 $b=a$。
* 若 $0<r<1$，[`match_in_cell`](../../SolitonClassification/Sheets/CellMatching.lean) 将方程化为 $\lambda(a)=r$ 和 $b=-a-P/2$。[`unique_match`](../../SolitonClassification/Sheets/CellSolutions.lean) 证明解唯一，且 $a$ 在开区间内。
* [`Matches.geometry`](../../SolitonClassification/Sheets/CellSolutions.lean) 证明两支的纵向速度相同，横向速度符号相反，行列式只在 $r=1/2$ 时等于零。此时 $a=0$。

## 两个关键步骤

[`phase_options`](../../SolitonClassification/Sheets/ReturnOscillator.lean) 用振子初值问题的唯一性和完整返回时间刻画所有等高相位。[`travel_strict`](../../SolitonClassification/Sheets/WaveDistance.lean) 排除纵向位置在任何区间内恒定的可能，因为这会导致 $M$ 和 $M'$ 同时为零。

本节只计算极限方程的解。对于 $r=1/2$，还要使用[实际位置差](../SignedSeparation/README.zh.md)判断附近交点的性质。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Sheets.CellGeometryAudit`。本组 9 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1520 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Sheets/CellGeometryAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Selected.Family.Sheets` 中 482 个声明，其中 344 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
