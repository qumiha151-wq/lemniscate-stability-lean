# 自交角的精确极限

用 $H=A^2$ 表示最大应力，$\alpha$ 表示自交处两条切线的夹角。在[整周期计数](../CollisionCount/README.zh.md)使用的返回序列上，固定返回的余数 $r$，令 $H\to\infty$。起始半波可随曲线移动，其慢时间须有极限。下列公式计算实际曲线的单位切向量行列式的绝对值。

## 相反相位

当 $r/N=1/2$，记极限参考系为 $z$，用 $w=z_{1,2}>0$ 表示相对应力。令 $B=\sqrt{2}/\sqrt{w}$，$C$ 为[带符号的分离系数](../SignedSeparation/README.zh.md)。则

$$
H^{2/3}|\sin\alpha|\longrightarrow
2\left|\frac{3C}{2B}\right|^{2/3}>0.
$$

[`return_angle`](../../SolitonClassification/Counting/ReturnAngle.lean) 给出该公式与严格正性。这比只给出量级多确定了首项常数。取两支各自的局部坐标，第二支反向，交点参数记为 $x,y$。

1. [速度展开](../../SolitonClassification/Counting/PhysicalSpeed.lean)把横向导数写为 $P(t)t^2+H^{-1}Q(t)$，当 $t\to0$ 且 $H\to\infty$ 时，$P\to B$，$Q\to0$。
2. [减去主三次项再用中值定理](../../SolitonClassification/Counting/MovingCubic.lean)，得到横向位移的精确表示。用[纵向位置相等](../../SolitonClassification/Counting/VerticalBalance.lean)消去两参数的差，[`Meeting.cubes`](../../SolitonClassification/Counting/CubicLimit.lean) 证明 $Hx^3$ 和 $Hy^3$ 同趋于 $-3C/(2B)$。
3. [切线行列式](../../SolitonClassification/Counting/ScaledDeterminant.lean)中两支各贡献一项。[还原物理切线](../../SolitonClassification/Counting/RestoredAngle.lean)时，两个速度的乘积趋于 $B^2$，恰好消掉行列式的相应因子。

## 其余返回

当 $0<r<N$ 且 $2r\ne N$，设 $u$ 为满足 `label u = r/N` 的唯一半波内相位，$M(u),V(u)$ 为标准振荡器的位置和速度。[`ordinary_limit`](../../SolitonClassification/Counting/OrdinaryAngle.lean) 给出

$$
|\sin\alpha|\longrightarrow 2M(u)^2 V(u)>0.
$$

[`Visit.angle`](../../SolitonClassification/Counting/VisitAngle.lean) 将两类极限应用到每个区间内的实际交点。这里的序列沿用 `Visit` 的取样、闭合及极限假设。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Counting.AngleLawAudit`。本组 15 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1635 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Counting/AngleLawAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Selected.Family.Sheets.Counting` 中 444 个声明，其中 324 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
