# 纯膨胀解达到最优对数系数

[分类索引](../NearMinimum/README.zh.md) · [径向投影](../../SolitonClassification/NearMinimum/RadialFluxLoss.lean) · [反射截点](../../SolitonClassification/NearMinimum/ReflectedCuts.lean) · [`Pure.BranchFamily.sharp`](../../SolitonClassification/NearMinimum/HalfCycleSharp.lean)

[半周期构造](../HalfCycleScale/README.zh.md)中每个指标趋于无穷的序列都满足

$$
\frac{(L-\Lambda_* A)A^{1/3}}{\log A}\longrightarrow
\frac{2c_*^2}{3\omega}.
$$

因此绝对误差也趋于零，可应用近极小序列的分类定理。证明将径向段的长度损失化为两个端点估计。

1. 令 $\beta$ 为弧长 $(R/2)^3$ 处的切角。用微分恒等式积分投影损失，得到 $R^3-|X(R^3)|\le 5|\beta|+(16+32L_0^4)/R$，其中 $L_0$ 是固定起始尺度。
2. 峰值两侧截点的位置之和为 $O(A^{1/3})$。反射将两点放到同一半周期并保持纵坐标。两段径向长度之和至少为 $DA$，故 $|\sin\beta|=O(A^{-2/3})$。小角约束给出相同的切角估计。
3. 通过应力控制截点越过 $R^3$ 的长度。两侧合计的径向长度至多为 $2DA+O(A^{-1/3})$，在对数尺度可忽略，余下的系数由已有的峰值段定理给出。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.NearMinimum.HalfCycleSharpAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1663 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/NearMinimum/HalfCycleSharpAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.NearMinimum` 中 3111 个声明，其中 2181 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
