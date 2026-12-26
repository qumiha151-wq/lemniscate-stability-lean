# 两端极限与差分方程

[分类索引](../NearMinimum/README.zh.md) · [前一步](../InteriorDecay/README.zh.md) · [研究稿第 2 节](../HighStress/NearMinimumClassification.md)

在两条实际径向弧各自用时的同一比例处比较状态。取第一条弧的时间为 $t$，第二条用 $\ell t$，其中 $\ell=D_2/D_1$。差分统一除以一个正数 $d$。设 $(\ell-1)/d\to\kappa=4U/3$。

## 核验内容

| Lean 模块 | 结论 |
| --- | --- |
| [MovingIntervals](../../SolitonClassification/NearMinimum/MovingIntervals.lean) | 把区间外的时间截到最近端点，提取局部一致收敛的子列。在始终落入区间内部的邻域中传递导数。 |
| [SecantWindows](../../SolitonClassification/NearMinimum/SecantWindows.lean) | 用前三分量的加权界及已证的第四分量界，同时提取 $t$ 有界和 $t-D_1$ 有界的差分极限。 |
| [EndpointFlows](../../SolitonClassification/NearMinimum/EndpointFlows.lean) | 把时钟系数 $\nu$ 和两个生成元系数并入系统。用有限时间内的连续依赖性验证中心的直线极限与截面处的冻结轨道，包括随序列移动的时间。 |
| [EndpointVariations](../../SolitonClassification/NearMinimum/EndpointVariations.lean) | `Aligned.front_d` 和 `Aligned.back_d` 给出两个极限在半直线内部满足的精确方程。 |

以 $(k,v,F,G)$ 为分量顺序。中心侧极限的前三项 $(X,Y,W)$ 满足
$$
X'=Y-\nu X/3,\qquad Y'=W-2\nu Y/3,\qquad W'=q_0 X-\nu W .
$$
截面侧令 $\xi=t-D_1$，冻结轨道为 $P$，冻结向量场为 $V$。这一侧的差分极限满足 $Z'=DV(P)Z+\kappa P'$。它仍含比较两个时间比例所产生的项。固定 $\xi$ 的变分要再扣除 $\kappa\xi P'$。

这里的子列提取以 `Aligned` 中的归一化界为前提。导数方程在开半轴上传递，端点值通过连续收敛保留。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.NearMinimum.EndpointVariationsAudit`。本组 5 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1614 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/NearMinimum/EndpointVariationsAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.NearMinimum` 中 1221 个声明，其中 853 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
