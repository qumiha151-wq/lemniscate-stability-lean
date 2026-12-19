# 由极限椭圆和可测量的量判定无自交

[局部间距](../../SolitonClassification/Limits/LoopSeparation.lean) · [一圈椭圆极限](../../SolitonClassification/Limits/EmbeddedLimit.lean) · [判据](../../SolitonClassification/Limits/EmbeddedThreshold.lean) · [核验记录](verification.json)

用 $A^2$ 表示最大应力，$w=|S|/A^2$，慢弧长为 $\tau=(s-o)/A$。这里说的[无自交](../../SolitonClassification/Limits/SelfIntersection.lean)是原曲线在每个长度为给定物理周期的半开参数区间上都单射。给同一条简单曲线指定多重覆盖周期也会破坏这一性质。

## 三个可单独使用的判据

固定 $\delta>0$，要求整条闭合曲线满足 $w\ge\delta$。在下表任选一行，并在该行右端的门槛以下固定一个严格较小的上界 $B$。则对所有最大应力充分大的曲线，只要所选量不超过 $B$，原曲线便无自交。

| 所选量 | 门槛 | Lean 定理 |
| --- | --- | --- |
| 周期长度 $L/A$ | $(8+4\delta)/\omega$ | [`embedded_by_length`](../../SolitonClassification/Limits/EmbeddedThreshold.lean) |
| 变号拐点数 $N_0/A^2$ | $4(1+\delta)\sqrt{3\pi/8}$ | [`embedded_by_count`](../../SolitonClassification/Limits/EmbeddedThreshold.lean) |
| 弯曲能 $E/A^3$ | $4E_0$，其中 $E_0=4D/3$ | [`embedded_by_energy`](../../SolitonClassification/Limits/EnergyEmbedding.lean) |

这些是充分条件。应力阈值依赖 $\delta$ 和 $B$，没有给出有效数值。证明也没有断言存在满足特定门槛的曲线。

## 一个不需要按尺度分类的短弧估计

设归一化位置在慢弧长相距 $x>0$ 的两点相同。记 $h=A^2$、$K=k/A$，$C$ 是应力的统一 Lipschitz 常数。由[应力投影和罗尔定理](../../SolitonClassification/Limits/ReturnArcEnergy.lean)，

$$
\int_{\rm arc} K^2/2\,d\tau\le Cx^2,\qquad
1\le h\int_{\rm arc}|K|\,d\tau.
$$

第一式把切向量投影到起点应力向量上。常向量的投影沿回到起点的弧段积分为零，剩下的误差至多是 $Cx^2$。第二式用初始切线方向的坐标做罗尔定理，得到弧段中有一点切线与初始切线垂直。配平方后对每个 $r>0$ 有

$$
r\le hx(Cx+r^2/2).
$$

若起点 $w\ge\delta$，充分短的弧段就有 $w\ge\delta/2$。[弯曲能误差界](../ArcEstimates/README.zh.md)和第一式给出 $hx\le M_\delta$。先取 $r$ 使 $M_\delta r<1$，再取 $x$ 使 $Cx\le r^2/2$，即得矛盾。因此只在起点要求正应力下界，便可[统一排除足够短的自交弧](../../SolitonClassification/Limits/LoopSeparation.lean)。

## 从极限回到原曲线

当归一化周期有有限极限且极限椭圆只绕一圈，[极限应力的正下界会传回原曲线](../../SolitonClassification/Limits/UniformFloor.lean)。若仍有自交，分出的两段弧长都不会缩到零。取子列后，极限椭圆在一圈之内就回到了同一点，与[单圈椭圆的单射性](../../SolitonClassification/Limits/SimpleEllipse.lean)矛盾。

因此反复出现自交的非退化极限至少绕两圈。[椭圆积分](../Ellipse/README.zh.md)、[周长下界](../../SolitonClassification/Limits/FrequencyCeiling.lean)和[拐点数公式](../Inflections/README.zh.md)分别给出上表的门槛。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Limits.LoopAudit`。本组 12 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 353 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Limits/LoopAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits` 中 1118 个声明，其中 879 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
