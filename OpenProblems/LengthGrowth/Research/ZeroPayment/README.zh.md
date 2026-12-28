# 从移动时刻到时间积分

[原稿第 2 节](../LongChords/PhaseThroughZeros.md) · [时钟传递](../../LengthGrowth/LongChords/ZeroLowerClock.lean) · [可测性](../../LengthGrowth/LongChords/ZeroVersions.lean) · [带权积分](../../LengthGrowth/LongChords/ZeroPayment.lean)

`LowerAt.error` 用反证处理时钟速度很小的时刻。如果截断后的误差沿子列有正下界，有限曲线的时钟速度在该子列上也有正下界，因而耗散有界，空间下极限估计适用。`LowerClock.transfer` 利用时钟的弱收敛传递截断目标，再用 Fatou 引理撤去截断。

`Version.slopes` 在活动时刻由可数差商得到空间导数的联合可测代表。`Limit.square_version` 用它处理两个投影方向的耗散。`Payment.bound` 与 `Payment.lower_bound` 将沿有界耗散时刻成立的权重条件转换为任意可测时间段上的积分估计。时钟速度为零的集合由 `gate_mul` 处理。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.ZeroPaymentAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 390 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/ZeroPaymentAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords.Recovery.Material.Zero` 中 868 个声明，其中 636 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
