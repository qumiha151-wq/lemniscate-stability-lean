# 从零极限应力直接过渡到正应力

[`turning_arcs`](../../SolitonClassification/Ray/TransitionExists.lean) 把[长弧存在定理](../RadialArcs/README.zh.md)延伸到回程开头。证明直接使用物理弧长方程。对于脱离零应力这一步，可以省去冻结轨道的远端分析和平均修正项。

## 结论

给定 $0<q\le10^{-13}$，设 $\alpha=q^2/240$。存在 $c,\delta>0$，使得对所有充分大的 $R$ 和 $|\beta|\le\delta$，可以构造中部角度为 $\beta$ 的达标长弧，且在 $0\le t\le c/4$ 上有

$$
\frac{|S(R^3(1+t))|}{R^6}\ge\frac{3\alpha}{R^4}+\frac c2 t .
$$

这也适用于同一初值盒中的所有达标轨道。因而在任意固定 $0<t\le c/4$ 处，缩放应力都有与 $R$ 无关的正下界。

## 证明的两步

[长弧末端](../../SolitonClassification/Ray/ExitScale.lean)有 $D(R^3)\ge8\alpha R^5$，其中 $D=-S\cdot X$。令 $N=R^3$。由单位速度和应力导数界，[整段满足](../../SolitonClassification/Ray/TurnBounds.lean) $N/2\le |X|\le2N$ 和 $|S|\le cN^2$。

1. **按当前应力选择步长。** 在满足 $D(s)\ge D(N)$ 的点，取 $r=\max(R,\sqrt{|S(s)|})$。由[初始强度估计](../../SolitonClassification/Ray/LocalFrequency.lean)，$|k(s)|/r$ 和 $|v(s)|/r^2$ 中至少有一项超过 $\alpha$。只要剩余弧长至少为 $1/r$，[单步增长](../LocalGain/README.zh.md)就保证 $D(s+1/r)-D(s)\ge2cN^2/r$。
2. **在最大值处只走一步。** 对任意末端 $b$，取 $D(s)-cN^2s$ 在 $[N,b]$ 上的最大点。该点满足 $D(s)\ge D(N)$。若能走完一步，最大值就会被超过，故 $b-s<1/r\le1/R$。剩余部分用 $D'\ge-cN^2$ 控制。[`step_maximum`](../../SolitonClassification/Ray/StepMaximum.lean) 把这个论证写成一般的实函数定理。

由此[在整个区间上](../../SolitonClassification/Ray/BandGrowth.lean)得到

$$
D(b)\ge 6\alpha R^5+cR^6(b-R^3)>0.
$$

再除以 $|X|\le2R^3$ 即得[应力下界](../../SolitonClassification/Ray/TurnGrowth.lean)。这一步还保证方向和振子相位在换向时不会因应力为零而失去定义。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Ray.TransitionAudit`。本组 8 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 101 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Ray/TransitionAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Ray` 中 701 个声明，其中 476 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
