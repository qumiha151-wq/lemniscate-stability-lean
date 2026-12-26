# 从单条波段的界到差分的一致界

[分类索引](../NearMinimum/README.zh.md) · [差分方程](../WaveDifferences/README.zh.md) · [符号比较](../OscillatorPulse/README.zh.md) · [研究稿第 3 节](../HighStress/NearMinimumClassification.md)

本节把长区间上的差分控制归结为单条轨道的估计、三个参数的差分界，以及固定相位上的起始极限。核心结论是 [`Cubic.sweep`](../../SolitonClassification/NearMinimum/PhasePropagation.lean)。

## 为什么差分保持有界

设共用的终点为 $b_n\to\infty$，$k_n b_n=H>0$。取足够大的固定 $a$，再令 $n$ 趋于无穷。在 $[a,b_n]$ 上假设两条波各自满足 `Region`，并具备 `Basic` 中的参数界。`Entry` 要求每个充分大的固定相位上，$m,W,Y,J,L$ 的归一化差分都趋于零。

1. 把差分分母乘以常数 $R\ge1$。令 $E$ 为新分母下 $m,W,J,Y$ 四个差分绝对值的最大值。只要 $E\le1$，由立方差恒等式就能控制 $A$ 的差分，所有误差系数随之有共同界 $K$。这个 $K$ 与 $R$ 无关。
2. 先选足够小的 $\varepsilon$，再把 $R$ 取到使两个驱动项的差分系数都不超过 $\varepsilon$。对充分大的 $a$ 有 $(\varepsilon+K/a)\exp(3KH)<1/2$ 及 $K/a<1$。
3. 如果首次达到 $E=1$，对两组方程及其负号形式使用比较定理，得到前三项都严格小于 1。最后一项由横向恒等式至多为 $K/t<1$。这与首次接触矛盾。恢复原分母只损失固定倍数。

## 传到终点

- [`segment`](../../SolitonClassification/NearMinimum/PhaseWeights.lean) 证明两个比较系统都有统一正的驱动积分下界。
- [`Travel.transit` 和 `Travel.torque`](../../SolitonClassification/NearMinimum/PhaseTransport.lean) 把长区间上的演化归入同一符号比较定理。`Travel.impact` 消除横向端点修正，`Travel.angular` 证明角度差分在后段一致趋于零。

这里仍须在几何问题中验证 `Region`、参数和固定相位起始条件，并使用实际闭合关系。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.NearMinimum.PhasePropagationAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1636 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/NearMinimum/PhasePropagationAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.NearMinimum` 中 2126 个声明，其中 1450 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
