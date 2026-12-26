# 最大半径的统一余项

[研究稿](../HighStress/UniformRadius.md) · [余项索引](../Remainders/README.zh.md) · [主定理](../../SolitonClassification/Remainders/UniformRadius.lean)

`uniform_radius` 同时给出研究稿公式 (1) 的两条估计。这里采用单位生成元归一化，$A^2$ 是应力模的最大值。支撑量有周期即可，证明无需假定曲线在此周期闭合。

当最远点落在小应力区时，先把该点的载荷模缩放到 1。在预定窗口内把应力截到一个固定高度。假如整个窗口都没有越过这一高度，带距离惩罚的选点法就在窗口内给出两个局部区间，与最远点的法向载荷下界矛盾。这一步见 [`local_contact`](../../SolitonClassification/Remainders/LocalLoad.lean)。

还原到慢时间后，所选点离最远点的距离至多是常数乘 $\delta^2$。[`nearby` 与 `local_radius`](../../SolitonClassification/Remainders/InnerContact.lean) 用单位速度把上界带回最远点。最后乘以 $A$，得到 $A^{-1/3}$ 量级的半径误差。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Remainders.UniformRadiusAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1609 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Remainders/UniformRadiusAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Remainders` 中 708 个声明，其中 547 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
