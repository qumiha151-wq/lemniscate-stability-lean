# 由极限曲线得到钟时方程

[验收项 L2](../../../Completion.zh.md) · [原稿式 (11)–(12)](../LongChords/PhaseCoordinates.md) · [输运抵消](../TransportLaw/README.zh.md) · [换元估计](../SpatialCosts/README.zh.md)

[`Balance.clocked_phase`](../../LengthGrowth/LongChords/ClockedPhase.lean) 以 L1 提取的 `Profile` 和 `Distribution` 为输入，证明两个坐标的钟时弱方程。对几乎每个内部钟时 $s$，记 $\alpha=\tau'(s)$。

- 若 $\alpha=0$，两个分量对每个固定周期光滑测试的速度读数均为零。这一步直接使用两项通量的消失，不除以钟速。
- 若 $\alpha>0$，两个分量共用下述正则切片，所得钟时速度是物理速度的 $\alpha$ 倍。

## 正则切片

记 $R=\sqrt S$，$W=S\xi$。相位坐标满足 $A_y=m/R$。把 $R,W$ 经 $A^{-1}$ 搬到相位圆上，令 $u=\sqrt R$。此时 $r=1/u^2$ 且 $\xi=W/R^2$。

1. [`layer_ae`、`Layer.root_rate` 和 `Layer.unit_rate`](../../LengthGrowth/LongChords/PhaseFields.lean) 从应力界和梯度耗散估计给出换元的正下界、振幅与方向场的正则性。
2. [`Layer.slice`、`Layer.mass` 和 `Layer.slopes`](../../LengthGrowth/LongChords/TransportedSlice.lean) 同时验证周期接缝、单位向量、闭合条件、$\int_0^P u^2\,da=m$ 和 $\widetilde X_a=\xi/u^2$。
3. [`Layer.speed_density` 和 `Layer.speed_pair`](../../LengthGrowth/LongChords/TransportedVelocity.lean) 把式 (10) 的两项通量改写为
   $$
     \partial_s\widetilde X=\alpha V,\qquad
     V=-3b u^4\partial_a(u^2\xi).
   $$
4. `Layer.law` 对每个分量给出与钟时无关的常数 $H$，使 $\alpha\int |V|^2\le H$。同一个 $H$ 也控制 $-2\widetilde X_a$ 和两项能量测试函数的带权导数平方积分。这给出了式 (12) 所需的逐切片估计。

这些结论在钟时中成立。物理时间上的绝对连续性还需要检验停钟区间和逆时间变换。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.ClockedPhaseAudit`。本组 5 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 347 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/ClockedPhaseAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords` 中 4958 个声明，其中 3587 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
