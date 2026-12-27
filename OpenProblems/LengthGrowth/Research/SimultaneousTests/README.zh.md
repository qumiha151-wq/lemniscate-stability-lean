# 全部连续空间测试的共同损失极限

[原稿式 (5) 和 (10)](../LongChords/MacroscopicPhase.md) · [前一步的对偶下界](../LocalDissipation/README.zh.md) · [共同零测集](../../LengthGrowth/LongChords/SimultaneousTests.lean)

## 选取同一子列

对每个时刻，把耗散视为作用在 $C([0,1])$ 上的正线性泛函。有限频率的作用是
$$
L_j(t,Q)=\alpha_j(t)\int_0^1 Q(y)g_j(y,t)f_j(y,t)^2\,dy .
$$
[`FiniteLoss`](../../LengthGrowth/LongChords/FiniteLoss.lean) 证明 $|L_j(t,Q)|\le(T+M^2)\|Q\|_\infty$。

[`CumulativeLoss`](../../LengthGrowth/LongChords/CumulativeLoss.lean) 对时间原函数在时间与测试的乘积空间上取共同子列。局部一致的连续性估计保证从可数稠密集推广到每一点。增量的正性和范数界在极限中保留。

[`LossDistribution`](../../LengthGrowth/LongChords/LossDistribution.lean) 的 `Dissipation.distribution` 构造正线性泛函 $\nu_t$，使任意连续空间测试和任意可测时间集 $E$ 都满足
$$
\int_E L_j(t,Q)\,dt \longrightarrow \int_E\nu_t(Q)\,dt,\qquad
\nu_t(1)=\Delta-\alpha(t)\quad\text{几乎处处}.
$$
求导时先固定时刻，从有界差商中同时选取所有测试的极限。对每个固定测试，它几乎处处等于时间原函数的导数。

## 统一例外集

[`SimultaneousTests`](../../LengthGrowth/LongChords/SimultaneousTests.lean) 把空间测试和分部积分需要的导数一起记录。`Distribution.simultaneous` 证明，除同一个零测时间集外，所有非负 $C^1$ 权重和 $C^1$ 测试向量同时满足前一步的对偶下界。因而可以在每个这样的时刻独立选择测试向量。

采用正线性泛函表示空间损失，允许它在空间上集中。构造只用可分性、紧性和实变量绝对连续性。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.SimultaneousTestsAudit`。本组 5 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 277 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/SimultaneousTestsAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords` 中 3346 个声明，其中 2338 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
