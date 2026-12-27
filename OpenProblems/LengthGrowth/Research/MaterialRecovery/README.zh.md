# 从相位坐标恢复原曲线长度

[验收项 L3](../../../Completion.zh.md) · [原稿](../LongChords/LengthRecovery.md) · [L2](../MarkedSquare/README.zh.md) · [Lean 结论](../../LengthGrowth/LongChords/MaterialRecovery.lean)

固定前两篇所取的同一子列。`LengthLimit.Run.length` 证明，对任意内部紧时间区间，原曲线归一化长度一致收敛到

$$
 \ell(t)=\frac1b\int_0^{\mathcal P}|\widehat X_a(a,t)|\,da .
$$

这里 $b$ 是归一振子的周期平均值。`Run` 把 [`Profile`、`Distribution` 和 `PhysicalPhase`](../OptimalVelocity/README.zh.md) 用同一个坐标变换联系起来。

- [`wave` 和 `slab`](../../LengthGrowth/LongChords/LengthInputs.lean) 从有限频率的原流给出振子、耗散和两个分量的演化估计。
- `Run.joint` 和 `Run.common` 在同一物理时间区间上得到连续的坐标变换，并在同一满测集上核实空间换元公式。
- `Run.material_data` 从逆时钟的一致收敛还原弯曲坐标中的位置。`Run.profiles` 将两个分量的剖面和全时刻的长度等式交给 [`Pair.original_length`](../LengthFromStress/README.zh.md)。

结论保留原稿的一致正应力下界。应力向量恢复和长度导数另行列出。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.MaterialRecoveryAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 366 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/MaterialRecoveryAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords` 中 5376 个声明，其中 3870 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
