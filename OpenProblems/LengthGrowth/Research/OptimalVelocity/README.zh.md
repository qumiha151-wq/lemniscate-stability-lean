# 物理时间中的能量恒等式、损失和投影

[验收项 L2](../../../Completion.zh.md) · [原稿第五、六节](../LongChords/PhaseCoordinates.md) · [运动方程](../PhaseRealization/README.zh.md)

### 每个内部时刻的能量

[`get_physical`](../../LengthGrowth/LongChords/InteriorEnergy.lean) 从已有极限 `Profile` 和 `Distribution` 选定右逆、物理时间曲线和共同的正则切片。令 $M=\int_0^P |\widehat X_a|^{-1}\,da$，$\ell=b^{-1}\int_0^P|\widehat X_a|\,da$。`PhysicalPhase.balances` 证明两者局部绝对连续，$M$ 严格递减，$\ell$ 严格递增。

`PhysicalPhase.agreement` 在任一内部时刻 $t=\tau(s)$ 的左右各取一段紧区间。其正则时刻稠密，且正则时刻上的能量与钟时能量一致。利用 $m$ 单调不增和 $M$ 连续，从左右两侧夹出 $M(\tau(s))=m(s)$。于是钟的仿射等式决定唯一的逆。`PhysicalPhase.no_stop` 排除了内部钟速为零的正测度集合。

### 原式 (2)–(3)

[`PhysicalPhase.energies`](../../LengthGrowth/LongChords/InteriorConvergence.lean) 以 $u=1/\sqrt r$ 表示同一组积分，在几乎每个内部物理时刻给出

$$
-M'=3b\int_0^P(8u^8 u_a^2+u^{10}|\xi_a|^2)\,da,\qquad
\ell'=3\int_0^P u^6 |\xi_a|^2\,da .
$$

`differential_bound` 和 `fourth` 给出原稿两条界，系数分别是 $24b/25$ 和 $(25/(96b))^{1/4}$。`space_time` 记录空间导数在 $L^2$ 中的连续迹与每个内部时刻的环带界。

`convergence` 证明原流的归一化能量、逆钟在内部紧区间一致收敛，并对每个连续时间测试核验原流耗散测度弱收敛到 $-M'\,dt$。这一论断不涉及两个端点的原子。

### 条件力

[`interior_exact`](../../LengthGrowth/LongChords/OptimalVelocity.lean) 在几乎每个内部钟时同时给出正钟速和局部损失测度等号。`Layer.projection` 证明平方优化中的两个系数正好是负物理速度的分量。`normal_coefficients` 将它们对法向量的配对写成原稿的两个相位分量。带标记的平方误差极限及小集合估计另行核查。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.OptimalVelocityAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 354 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/OptimalVelocityAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords` 中 5077 个声明，其中 3674 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
