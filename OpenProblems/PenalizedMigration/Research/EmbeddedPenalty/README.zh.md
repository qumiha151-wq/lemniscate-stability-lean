# 初始简单曲线在有界长度惩罚区间上的整体迁移

[正惩罚主定理](../../PenalizedMigration/Carrier/EmbeddedPenalty.lean) · [自由流解析构造](../../../Migration/Research/EmbeddedMigration/README.zh.md) · [分步证明](../Simple/README.zh.md) · [复核记录](verification.json)

对任意 `B≥0`、`Γ≥0`，[`crossing`](../../PenalizedMigration/Carrier/EmbeddedPenalty.lean)证明可以选定一条光滑简单闭曲线 `U`、正时间 `T` 和正余量 `a`。对于每个 `0≤γ≤Γ`，都存在从同一条 `U` 出发的光滑正则流 `G`，满足

* 速度向量为 `(−kₛₛ−k³/2+γk)N`，这里 `N` 为单位法向量；
* 初值严格位于水平轴上方，`G(T)` 的每一点高度均小于 `−(B L(U)+a)`。

初值、分隔线、时间、余量都在选取系数之前确定。允许终时曲线自交。

## 可以指定哪些量

| 要求 | 已证范围 |
| --- | --- |
| 初始方向 | [`oriented`](../../PenalizedMigration/Carrier/EmbeddedPenalty.lean)允许预先指定转数 `+1` 或 `−1`。每条运动在一段正时间内保持嵌入，这段时间可以依赖于系数。 |
| 初始总长度 | [`oriented_family`](../../PenalizedMigration/Carrier/EmbeddedPenalty.lean)给出 `D,τ,σ>0`。任给 `L>0`，可选择长度为 `L` 的同一个初值，适用于 `ΓL²≤D` 的全部区间，时间为 `L⁴τ`，余量为 `Lσ`。这是充分条件。 |
| 多重覆盖 | [`signed_family` 和 `short_lengths`](../../PenalizedMigration/Carrier/EmbeddedPenalty.lean)先固定任意非零转数，按全部遍历的总长度计算间隔比。初始嵌入当且仅当转数的绝对值为一。 |
| 所有转数共用同一条运动 | [`shared_family`](../../PenalizedMigration/Carrier/EmbeddedPenalty.lean)对每个系数先选定运动，再作不同方向和次数的遍历。此时共用的是绝对间隔，乘在 `B` 后面的是单圈长度。 |

各长度族中的初始弯曲能量乘初始长度保持不变。

## 证明关系

[`WeightedOval.exists_switch`](../../../Migration/Migration/Carrier/WeightedOval/EmbeddedMigration.lean)给出实际自由流的切换实例。[物理时间的连续依赖](../FreeToPenalty/README.zh.md)保留严格间隔，[统一缩放](../UniformPenaltyScaling/README.zh.md)再把小系数区间放大到所需范围。最后应用[有向遍历定理](../CommonSwitch/README.zh.md)。这里不需要零转数的分段轨道证书。

## 初始能量

[带惩罚的能量公式](../PenaltyEnergy/README.zh.md)还允许独立指定初始能量与长度之积的下限。充分小的长度范围可以随这个下限变化。

## 复核

在 [PenalizedMigration](../../) 运行 `lake build PenalizedMigration.Carrier.EmbeddedPenaltyAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1775 个模块，未变动的依赖按哈希复用。[公理检查](../../PenalizedMigration/Carrier/EmbeddedPenaltyAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.AnalyticPenalty` 中 8 个声明，其中 7 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
