# 振荡弧的相位和、奇偶性与实际拐点数

[`Radial.CutPair.label`](../../SolitonClassification/NearMinimum/CountedWave.lean) · [两端相位](../../SolitonClassification/NearMinimum/SignedPhases.lean) · [分类索引](../NearMinimum/README.zh.md)

这是[分类研究稿第 1 节](../HighStress/NearMinimumClassification.md)式（3）和紧接其后的计数结论。

## 计数的区间

从标记点 $x$ 出发，沿两个方向的首次径向截面距离分别为 $R_+,R_-$，总周期为 $L$。`Radial.interval_eq` 给出实际弧长坐标下的振荡开弧

$$
  (x+R_+-L,\ x-R_-).
$$

[`Radial.wave`](../../SolitonClassification/NearMinimum/RegularWave.lean) 证明在整个闭弧上应力都非零。两端沿向内方向读取，按各自符号反射后，曲率和曲率导数都为正。证明覆盖了从小截面到首次碰球的过渡层。

## 同一个相位积分

在共同的慢坐标下，使用原曲线的振子时钟。左端相位加上正向积分，右端相位加上反向积分。`Wave.Lit.lift` 证明它们给出的正是实际的归一化曲率和导数。将振子的相位原点移到正最大值，两端初相位均在 $(-P/4,0)$。

设 $n$ 为上述开弧上真实曲率零点数。`Wave.Label.phase_sum` 给出每一点的精确等式

$$
 \phi_+(s)+\phi_-(s)=nP/2 .
$$

两端符号相同当且仅当 $n$ 为奇数，相反当且仅当 $n$ 为偶数。这里只统计振荡弧，径向回程的零点另计。

## 为什么不会重复计数

不要求相位在整条弧上单调。`Wave.Regular.rising` 证明相位在每个零点层的导数严格为正，因此同一层至多穿过一次。由两端相位范围和介值定理，恰好穿过连续的 $n$ 个层。`Wave.Label.physical_count` 将有限集的计数传回原弧长，`Wave.Label.physical_simple` 证明每个零点均为单零点。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.NearMinimum.CountedWaveAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1595 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/NearMinimum/CountedWaveAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.NearMinimum` 中 396 个声明，其中 301 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
