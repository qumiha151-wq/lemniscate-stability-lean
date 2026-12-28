# 穿过应力零点的轨道平均

[原稿](../LongChords/PhaseThroughZeros.md) · [局部振荡轨道](../../LengthGrowth/LongChords/ZeroOscillator.lean) · [加权平均](../../LengthGrowth/LongChords/ZeroModes.lean)

以 $R=\sqrt S$ 表示振幅。对均值为零的轨道函数 $H$，令 $Q$ 是它的周期原函数。`oval_value` 使 $Q$ 成为单位轨道上的单值函数。`Axis.lift` 只在当前应力非零的邻域提升相位。

用 $\epsilon S^2 Q$ 作校正。它在零应力处的导数为零，在正应力处的导数为 $gR^5H$ 加一项可积误差。`Axis.dpulse` 在全线上给出该恒等式。`Axis.prim_estimate` 对每个空间原函数以尺度乘有界常数控制误差。

`ModesLimit.density` 在有界耗散的切片序列上给出 $b g_j R_j^6$ 对连续测试函数的极限 $mR^4$，其中 $b$ 为原稿指定的轨道均值。`ModesLimit.centered` 给出相同权重下中心化矩的消失。这两个入口还允许一致收敛的移动测试函数。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.ZeroModesAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 379 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/ZeroModesAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords.Recovery.Material.Zero` 中 632 个声明，其中 456 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
