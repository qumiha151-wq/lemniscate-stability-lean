# 从径向段选出唯一的出发轨道，允许镜像

[`Front.frozen`](../../SolitonClassification/Excess/FrozenDeparture.lean) · [证明索引](../LengthExcess/README.zh.md) · [研究稿第 1 节](../HighStress/LogarithmicLength.md)

设参考半径为 $R$，小参数 $d=R^{-2/3}$。慢时间是弧长除以 $R$，快速时间每增加 1，慢时间增加 $d^2$。记

$$ z=(K,V,P,G)=(k/R^{1/3},k_s/R^{2/3},-F/R,G_{\rm phys}/R). $$

在径向出发位置附近，`Front` 要求负侧的两个支撑分量 $P,G$ 局部一致趋于 $0,1+t$，交界处 $P^2+G^2\to 1$，正侧每个固定慢时刻的缩放应力有正极限。另要求 $d\to0$、膨胀系数趋于 1、旋转系数趋于 0。无需预设出发截面或应力增长速度。

**结论**　取子列后，可找到趋于交界的时刻，从那里放大得到有符号的极限轨道。在每个有限的快速时间区间上，极限由同一个初值确定。其纵向投影趋于正无穷，横向偏移趋于 $\sigma C_{\rm f}$，其中 $\sigma=\pm1$，$C_{\rm f}\le-1/100$ 与轨道选择无关。

## 证明

1. [径向小量](../../SolitonClassification/Excess/StraightLoad.lean)　若 $|K|+|V|$ 没有趋零，可以缩短快速时间单位，使 $|\lambda K|+|\lambda^2 V|$ 正好等于固定的小数，$0<\lambda\le1$。缩放后的四个分量有界。对未缩放的 $P$ 求导并通过极限，得到 $0=-K_*G_0$，其中 $G_0>0$。因此极限曲率和它的导数都恒为零，与选取尺度的等式矛盾。
2. [第一次离开小球](../../SolitonClassification/Excess/FrozenDeparture.lean)　以 $(0,0,0,1)$ 为球心。固定负侧的充分短区间，再看第一次离开半径 $10^{-9}$ 的球的时刻。上一步排除提前离开，正侧的应力排除延迟离开。球面的紧性给出极限初值。
3. [负时间极限](../../SolitonClassification/Excess/FrozenRest.lean)　极限轨道的整个过去留在闭球内。量 $-(K^2G/2+VP)$ 的导数是 $P^2$。把时间向负无穷平移，每个极限都只能是球心。
4. [两种符号](../../SolitonClassification/Excess/SignedOffset.lean)　球面排除了常值轨道。[小轨道唯一性](../../SolitonClassification/Spiral/InletSeparation.lean)迫使 $K+V-P$ 非零。必要时取镜像，即可应用[解析符号定理](../../SolitonClassification/Spiral/UniversalOffset.lean)。

这里先取曲线序列的极限，再让快速时间趋于无穷。要把偏移传到原曲线的振荡段中部，还需控制两个时间尺度之间的误差。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Excess.FrozenDepartureAudit`。本组 5 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1499 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Excess/FrozenDepartureAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Excess` 中 156 个声明，其中 100 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
