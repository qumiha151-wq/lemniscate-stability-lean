# 自由流迁移的方向、转数和初始嵌入区间

[完整定理](../../Migration/Carrier/WeightedOval/FreeMigration.lean) · [解析构造](../EmbeddedMigration/README.zh.md) · [转数定义](../../Migration/Carrier/TurningTheorem.lean)

## 简单闭曲线可指定方向

给定 `n=1` 或 `n=−1`、初始总长度 `L>0` 和任意实数 `R`，[`oriented`](../../Migration/Carrier/WeightedOval/FreeMigration.lean)给出自由弹性流及 `0<r<T`，满足以下条件。

* 曲线在 `[0,r]` 保持嵌入，在 `[0,T]` 保持正则，转数恒为指定的 `n`。
* 初始曲线长度为 `L`，每一点严格位于水平轴上方。
* 时刻 `T` 每一点的高度均小于 `−max(R,0)`。

[`early`](../../Migration/Carrier/WeightedOval/FreeMigration.lean)利用弦长与参数间距之比的正下界在一阶扰动下的稳定性，证明任一光滑运动从嵌入曲线出发时在某个正长度时间区间保持嵌入。这个区间可依赖于该运动。

## 多重遍历

[`prescribed`](../../Migration/Carrier/WeightedOval/FreeMigration.lean)对任意非零整数 `n`、任意 `B≥0` 和 `L>0` 证明 [`Degree.FreeTarget n B L`](../../Migration/Carrier/PrescribedTurn.lean)。间隔超过 `BL`，这里的 `L` 统计所有遍历的总长度。先把单圈目标提高 `|n|` 倍，再选择方向和遍历次数，可以抵消总长度增加的因子。

当 `|n|>1` 时，初值是同一条简单曲线的多重覆盖。零转数由另一个[独立的自由流例子](../../KernelReplay/README.zh.md)处理，不包含在本定理中。

## 接续证明

[迁移解的初始能量](../EnergySequence/README.zh.md)证明严格迁移的同一组光滑解满足初始长度与能量极限。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.WeightedOval.FreeMigrationAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1617 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/WeightedOval/FreeMigrationAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.WeightedOval` 中 399 个声明，其中 317 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
