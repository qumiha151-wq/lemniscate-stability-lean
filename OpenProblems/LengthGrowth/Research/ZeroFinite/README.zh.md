# 有限曲线的尺度不等式

[原稿第 3、4 节](../LongChords/PhaseThroughZeros.md) · [端点重叠](../../LengthGrowth/LongChords/ZeroOverlap.lean) · [分部积分](../../LengthGrowth/LongChords/ZeroEndpointErrors.lean) · [速度误差](../../LengthGrowth/LongChords/ZeroVelocityErrors.lean) · [有限不等式](../../LengthGrowth/LongChords/ZeroFinite.lean)

`Cap.bridge_total` 对一个周期内的偏移积分。相同端点的乘积保留在同一个空间积分里，不同端点的乘积成为两个积分的乘积。这给出 `Cap.overlap_bound`。`Cap.integrated_flux` 把空间导数移到测试函数上，再用上述界控制误差。

对任意 $0<a\le b\le1$ 和 $0\le t\le s\le1$，`Cap.Finite.band` 验证
$$
 \int_a^b\bigl[E_j(s,h)-E_j(t,h)+L_j(h)-J_j(h)\bigr]\frac{dh}{h}
 \le B_j(b)-B_j(a)+(s-t)\epsilon_j C(a,k,\delta,T,M,c).
$$
这里 $L_j$ 是乘上非负权重的平方损失在时间区间上的积分，$J_j$ 是正则速度的贡献。`Cap.Finite.rim_cap` 给出的边界项上界与 $j$ 和弦长无关。固定 $a,k,\delta>0$ 才让 $j$ 趋于无穷。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.ZeroFiniteAudit`。本组 5 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 416 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/ZeroFiniteAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords.Recovery.Material.Zero` 中 1501 个声明，其中 1128 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
