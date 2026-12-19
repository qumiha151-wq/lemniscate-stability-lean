# 归一化拐点数的极限与双侧界

[周期公式](../../SolitonClassification/Limits/InflectionMoments.lean) · [最短长度的取等情形](../../SolitonClassification/Limits/ShortestCounts.lean) · [有限应力下的误差](../ArcEstimates/README.zh.md) · [核验记录](verification.json)

设 $A^2$ 是最大应力，$w$ 是应力与最大应力之比，$L$ 是闭合周期的实际弧长。记 $l=L/A$，$N_0$ 是半开周期内曲率变号的零点数，$V=\int|k|\,ds$。本页的归一化取 $n=N_0/A^2$，$v=V/A^2$。常数满足

$$
\kappa_*=\frac{\sqrt 2}{\mathrm{cycle}}\frac{\pi}{2\omega}
=\sqrt{\frac{3\pi}{8}}.
$$

最后一步见 [`kappa_value`](../../SolitonClassification/Limits/InflectionUnit.lean)。

## 任意闭合周期

给定 $\varepsilon>0$，最大应力充分大后，对于所有闭合周期有

$$
\kappa_*-\varepsilon<n<
\kappa_*(1+b(l)^2)+\varepsilon,\qquad
b(l)=\frac{l-l_0}{(1-\gamma)(2/\omega)},\qquad l_0=2(1/\omega+D).
$$

- [下界](../../SolitonClassification/Limits/InflectionFloor.lean)只用应力峰值两侧长度固定的两段，允许 $l$ 无界。若全程 $w\ge\delta>0$，则[下界提高](../../SolitonClassification/Limits/StrongInflections.lean)到 $2(1+\delta)\kappa_*-\varepsilon$。反过来，给定变号拐点数上界，最大应力也有统一上界。
- [二次方上界](../../SolitonClassification/Limits/InflectionCeiling.lean)对直径型和椭圆型同时成立。直径型用[回程上的半径和](../Deficit/README.zh.md)。对椭圆型，轴比为 $t$ 时，从 $\sqrt{\cos^2 x+t^2\sin^2 x}\ge(1-t^2)|\cos x|+t^2$ 得到[周长下界](../../SolitonClassification/Limits/FrequencyCeiling.lean)。极长的周期则用线性估计。
- 若 $l\to l_0$ 且 $A\to\infty$，[`shortest_counts`](../../SolitonClassification/Limits/ShortestCounts.lean) 给出 $n\to\kappa_*$ 和 $v\to\pi\kappa_*$。把所有不同零点都计入时，归一化极限同样是 $\kappa_*$。

## 给定极限轨迹

设 $A\to\infty$，沿子列在每个紧区间上得到[极限轨迹](../Limits/README.zh.md)，且 $l$ 收敛到有限值。此时 $v$ 的极限是下表结果的 $\pi$ 倍。两种零点计数给出相同极限。

| 极限类型 | $n$ 的极限 | Lean 定理 |
| --- | --- | --- |
| 直径链，每次穿越的归一化半径为 $r_j$ | $\kappa_*\sum_j r_j^2$ | `chain_counts` |
| 椭圆，短长轴之比为 $t$，转过 $q$ 圈 | $2q(1+t^2)\kappa_*$ | `ellipse_counts` |

直径链可以有可数多个穿越。各次穿越按出现次数计入，求和与能量公式见[周期求和](../Duration/README.zh.md)。`support_counts` 还适用于闭合曲线中标量应力的任意正周期，极限为直径链时无需要求这一段本身闭合。[移动端点定理](../../SolitonClassification/Limits/MeasuredArcs.lean)同时处理三个物理量在任意有界收敛区间上的极限。

以上结论约束可能的极限轨迹。每一类轨迹能否由实际闭合曲线实现需要单独证明。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Limits.InflectionAudit`。本组 13 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 344 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Limits/InflectionAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits` 中 1095 个声明，其中 857 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
