# 原流的长度和应力

[验收项 L3](../../../Completion.zh.md) · [原稿](../LongChords/LengthRecovery.md) · [长度部分](../MaterialRecovery/README.zh.md) · [Lean 总结论](../../LengthGrowth/LongChords/ActualRecovery.lean)

`LengthLimit.actual_recovery` 的输入是 L1 和 L2 的同一组 `Profile` 和 `Distribution`。结论使用同一极限坐标和同一条子列。设 $L$ 为原曲线的归一化长度极限，$b$ 为单位振子的周期平均值，$X$ 为弯曲坐标中的位置。在每个 $[a_0,b_0]\subset(0,T)$ 上有

$$
 L_j/K_j\longrightarrow L=\frac1b\int_0^{\mathcal P}r\,da,\qquad
 W_j\longrightarrow M\,X_y/|X_y|^2 .
$$

第一项在时间上一致收敛。第二项的 `StressLimit` 是两分量空间平方误差的积分之和在时间上一致趋于零。$L$ 在这个闭区间上绝对连续且严格递增，几乎处处有

$$
 L'=3\int_0^{\mathcal P}\frac{|\xi_a|^2}{r^3}\,da .
$$

### 包括例外时刻的证明

1. [`Run.profiles`](../../LengthGrowth/LongChords/MaterialRecovery.lean) 和 [`Pair.vector`](../../LengthGrowth/LongChords/ReverseStress.lean) 给出反演变量到 $X_y$ 的强收敛。
2. [`keep_floor`](../../LengthGrowth/LongChords/StressFloor.lean) 把 $X_y$ 的模长低于阈值的部分取平方。它的积分受强收敛误差控制。因此在每个内部时刻，空间上几乎处处满足反演所需的下界。`inverse_sq` 检查反演后的平方可积性。
3. `actual_inverse` 和 `live_convergence` 核实有限频率两分量的反演公式和质量收敛。`Run.full_stress` 由此得到原应力的结论。`short_intervals` 核验原稿式 (8)，`small_force` 处理瞬时耗散。
4. [`PhysicalPhase.balances` 和 `energies`](../OptimalVelocity/README.zh.md) 给出绝对连续性、严格增长和导数。空间积分用 `Phase.Slice.expansion` 表示。

Lean 在中间步骤采用已核实的[变半径平均与平方范数方法](../LengthFromStress/README.zh.md)。原稿里一般光滑测试函数的推导保留作解释，验收依据为长度和两分量应力的最终命题。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.ActualRecoveryAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 368 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/ActualRecoveryAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords` 中 5388 个声明，其中 3879 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
