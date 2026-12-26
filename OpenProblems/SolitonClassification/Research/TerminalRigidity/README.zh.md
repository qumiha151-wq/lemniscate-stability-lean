# 径向截面处的差分刚性

[分类索引](../NearMinimum/README.zh.md) · [两端极限](../EndpointVariations/README.zh.md) · [研究稿第 2 节](../HighStress/NearMinimumClassification.md)

设 $D_1,D_2$ 是两条实际径向弧走到相同截面所用的时间，$\ell=D_2/D_1$。在两弧上取时间 $D_1+\xi$ 和 $D_2+\ell\xi$，其中 $\xi\le0$。用上一节的归一化因子 $d$ 作差商，$\kappa=\lim(\ell-1)/d$。记冻结极限为 $P$。

**结论**　在 `Aligned` 的假设下，四个分量的差商在该窗口中收敛到
$$
                         Z(\xi)=\kappa\,\xi P'(\xi).
$$
特别地，两截面值的差都是 $o(d)$。结论允许 $\xi$ 随序列变化并趋于任意有限非正数，对整列成立。

## 证明

1. [PastEquation](../../SolitonClassification/NearMinimum/PastEquation.lean) 从差分极限中扣去 $\kappa\xi P'$，得到齐次线性化解 $W$。它至多线性增长。沿负半轴使用权重 $(32-\xi)^2$，任意小的权重倍数都能在足够远的左端控制它。
2. [FrozenRigidity](../../SolitonClassification/NearMinimum/FrozenRigidity.lean) 证明 $P_F Z_F+P_G Z_G$ 为常数。径向内段的第四分量差分趋于零，故该常数为零。相同恒等式也适用于 $W$，进而 $|W_G|\le|W_F|$。前三个分量服从一个小扰动的循环系统。用两点能量估计和零终端和排除非零解。这里仅要求右端点处连续，求导只在开半轴上进行。
3. [TerminalRigidity](../../SolitonClassification/NearMinimum/TerminalRigidity.lean) 将这些条件逐一还原到真实径向弧。`Aligned.terminal_window` 给出上式，`Aligned.terminal` 将截面结论转回原来的 $(k,v,-F,G)$ 约定。

该结论解决了比较截面初值时因时间伸缩产生的问题。中心端还需借助两个方向的拼接条件。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.NearMinimum.TerminalRigidityAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1617 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/NearMinimum/TerminalRigidityAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.NearMinimum` 中 1299 个声明，其中 911 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
