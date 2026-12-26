# 径向回程的唯一中心标记

[`center_window` 和 `only_mark`](../../SolitonClassification/NearMinimum/UniqueMark.lean) · [证明索引](../NearMinimum/README.zh.md) · [研究稿第 1 节](../HighStress/NearMinimumClassification.md)

设 $G=\langle\mathcal D X,T\rangle$，$F=-\langle\mathcal D X,N\rangle$。在径向回程的两个固定内点之间，取 $G=0$ 作为弧长原点。区间由 `core` 精确指定，不包含另一侧振荡弧的中心。

若 $A\to\infty$ 且 $L-\Lambda_* A\to0$，则这个标记最终存在且唯一，位置、曲率、曲率导数和法向载荷同时满足

$$
 X\to0,\qquad k\to0,\qquad k_s\to0,\qquad F\to0,\qquad G_s\to1 .
$$

这里均为原始弧长和原始物理量。在慢时间中，标记趋于径向回程中点 $1/\omega+D$。`center_window` 给出固定精度下统一的正误差范围。

## 证明

1. [`RadialMark`](../../SolitonClassification/NearMinimum/RadialMark.lean) 用两端的支撑量确定 $G$ 异号，得到零点。
2. [`BoundedMark`](../../SolitonClassification/NearMinimum/BoundedMark.lean) 复用[切向恢复](../TangentRecovery/README.zh.md)的观察尺度。假如尺度趋于无穷，重标度后的位置模趋于 $1$，法向载荷却趋于零。在 $G=0$ 处两者矛盾。
3. [`PhysicalStraightening`](../../SolitonClassification/NearMinimum/PhysicalStraightening.lean) 将标记处的有界数据取极限，得到真实弧长下的极限常微分方程。极限切向恒定，逐次使用方程即得 $k=k_s=F=0$。结合 $G=0$ 得到极限位置为零。
4. 每个零点最终都有 $G_s=a-kF>0$，由向上穿越的唯一性推出标记唯一。将原点平移至标记，有界弧长窗口上的极限是一条单位速度直线，支撑数据 $(k,k_s,-F,G)$ 趋于 $(0,0,0,s)$。

这一标记为两个向外的径向初值问题提供同一个弧长原点。它并不预先要求曲线经过相似中心。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.NearMinimum.UniqueMarkAudit`。本组 5 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1586 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/NearMinimum/UniqueMarkAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.NearMinimum` 中 75 个声明，其中 60 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
