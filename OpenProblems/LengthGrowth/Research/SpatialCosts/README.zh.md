# 空间换元与能量估计

[验收项 L2](../../../Completion.zh.md) · [原稿第四节](../LongChords/PhaseCoordinates.md) · [式 (10)](../TransportLaw/README.zh.md)

这里核对式 (11)–(12) 需要的空间换元和估计。这一步的结论限于正则切片，所用的下界不会施加在停钟集合上。

1. 在 [`RegularGauge`](../../LengthGrowth/LongChords/RegularSubstitution.lean) 中，$A'=n\ge\delta>0$，且 $A(y+1)=A(y)+P$。`circle` 和 `finite` 对换元后的积分与可积性分别给出证明，不要求 $A(0)=0$。
2. `wrapped_ac` 把原来在 $[0,1]$ 上首尾值相等的绝对连续函数 $f$ 周期延拓后，与 $A^{-1}$ 复合得到 $F$。证明得到
   $$
     \int_0^P |F'(a)|^2\,da\le \delta^{-1}\int_0^1|f'(y)|^2\,dy .
   $$
   导数只在开区间内部逐点比较，跨接缝处的绝对连续性由原函数公式保证。
3. [`Rated`](../../LengthGrowth/LongChords/SpatialCosts.lean) 用同一上界记录函数的绝对值和 $\alpha\int |F'|^2$。`Rated.tangent`、`Rated.grad` 和 `Rated.velocity` 分别核对切向量、两项能量测试和演化方程中的速度。速度估计直接使用 $-3bu^4\partial_a(u^2\xi)$，保留权重 $\alpha$，其中 $u=r^{-1/2}$。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.SpatialCostsAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 343 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/SpatialCostsAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords` 中 4810 个声明，其中 3485 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
