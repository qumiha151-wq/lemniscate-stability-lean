# 包含零应力的角向投影

[原稿第 2 节](../LongChords/PhaseThroughZeros.md) · [三次测试](../../LengthGrowth/LongChords/ZeroCubic.lean) · [弱抵消](../../LengthGrowth/LongChords/ZeroAngular.lean) · [力的投影](../../LengthGrowth/LongChords/ZeroProjection.lean)

`Angular.gauge` 使用空间通量的变差界。`Angular.cancel` 沿用三次曲率恒等式，其误差只用到上界和弯曲质量正下界。`Angular.contains` 允许应力模为零。

`Angular.Vanish.weight` 利用恢复的应力对弱抵消关系加权。正应力时沿用原有的角向反演。在应力为零时，切向和法向坐标都为零，`Angular.defect_zero` 直接证明投影误差消失。`Angular.glue` 将各纤维的估计合并。

`Angular.translation_projection` 给出式 (7) 的积分形式。它针对每个连续周期空间测试和可测时间集合成立。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.ZeroProjectionAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 396 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/ZeroProjectionAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords.Recovery.Material.Zero` 中 980 个声明，其中 728 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
