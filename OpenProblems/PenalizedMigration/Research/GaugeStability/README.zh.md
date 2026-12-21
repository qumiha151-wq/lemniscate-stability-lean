# 等速自由流的稳定性与迁移

[`Winding.Gauge.stable`](../../PenalizedMigration/Carrier/GaugePersistence.lean)只要求已给定一条光滑闭浸入自由流，参数周期为 $2\pi$，每个时刻等速，平均切向速度为零。任取定义区间内的两个时刻 $a<b$，对所有充分小的实惩罚系数都有光滑纯法向解，初始参数化恰为 $D(a)$。在 $0\le s\le b-a$ 上，新解的曲线像与 $D(a+s)$ 在双向距离下一致接近。无需另给惩罚流的存在性或比较估计。

## 去掉零系数重建假设

[物理时刻比较定理](../CommonClock/README.zh.md)需要在零系数时认出原路径。证明依次核对以下量。

1. [切线和应力](../../PenalizedMigration/Carrier/GaugeReadout.lean)由实值切线角和空间导数确定。取零平均值的条件给出切向速度。
2. [半径](../../PenalizedMigration/Carrier/RecoverRadius.lean)的对数和重建值的对数有相同导数，起始值相同。
3. [速度分解](../../PenalizedMigration/Carrier/RecoverVelocity.lean)同时给出两个分量。由[平面位置恢复](../../PenalizedMigration/Carrier/RecoverPosition.lean)可知，整条曲线在每个参数点的绝对位置相同。这保留了迁移所依赖的平移量。
4. [物理时钟](../../PenalizedMigration/Carrier/RecoverClock.lean)从 $a$ 开始累计。用一个稍晚于 $b$ 的内部时刻构造基准路径，就能在指定的闭区间 $[a,b]$ 上比较。

## 对迁移的推论

[`Gauge.crossing`](../../PenalizedMigration/Carrier/GaugeMigration.lean)以一条满足上述条件的自由流为输入。若它在 $a$ 时刻嵌入且两片之间的定向间隔严格大于 $B L(D(a))$，$B\ge0$，则任意 $\Gamma\ge0$ 都有一条共同的光滑嵌入初始曲线和一个共同观察时间，使每个 $\gamma\in[0,\Gamma]$ 的惩罚流都越过同一条水平线并保留严格间隔。这里允许相似变换，尚未给出任意 $B$ 所需的自由流例子。

## 接续证明

[自由流与整段惩罚系数的等价性](../FreeToPenalty/README.zh.md)保留原初始参数化，去掉等速和平均切向速度的限制。

## 复核

在 [PenalizedMigration](../../) 运行 `lake build PenalizedMigration.Carrier.GaugeStabilityAudit`。本组 9 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 732 个模块，已有依赖按源码和编译对象的哈希核对后复用。[公理检查](../../PenalizedMigration/Carrier/GaugeStabilityAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Winding` 中 245 个声明，其中 198 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
