# 识别正则速度的弱极限

[原稿第 2 节](../LongChords/PhaseThroughZeros.md) · [法向力](../../LengthGrowth/LongChords/ZeroTraction.lean) · [投影速度](../../LengthGrowth/LongChords/ZeroVelocity.lean)

`Angular.read_test` 对实际曲线换元。`Angular.traction_limit` 在有界耗散时刻用应力分量的绝对连续性和分部积分识别法向力极限。`Angular.projected` 撤去对加权法向力的截断，并传到时钟积分。

`Angular.finiteR` 是式 (4) 的正则速度分量。`Angular.regularR` 是 −3bαS/m 乘相应应力分量的空间导数。`Angular.tested` 给出这两个量对任意连续周期空间测试和可测时间集合的配对收敛。`Angular.rad_cap` 在极限中保留了应力模的上界。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.ZeroVelocityAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 398 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/ZeroVelocityAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords.Recovery.Material.Zero` 中 1037 个声明，其中 775 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
