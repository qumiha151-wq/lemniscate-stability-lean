# 从真实曲线的能量损失构造公共时钟

[原稿](../LongChords/MacroscopicPhase.md) · [逆时间变换](../PhaseLoss/README.zh.md) · [长度换元](../CoordinateLength/README.zh.md) · [Lean 证明](../../LengthGrowth/LongChords/PhysicalConvergence.lean)

## 真实耗散与增长率

[`Material.rate` 和 `actual_cost`](../../LengthGrowth/LongChords/FlowDissipation.lean) 使用 `ForwardImmersion.IsNormalFEF` 的能量恒等式与耗散变分。若 $\|W\|_\infty\le M K^2$，则
$$
 |k|\le\sqrt{2MK^2},\qquad |k_s|\le MK^2,\qquad
 \epsilon^2 d'\le152M^2 d,\quad
 d=K^{-3}\int F^2\,ds,\quad\epsilon=K^{-2}.
$$
这里的 $W$ 是原曲线应力。系数 $152$ 来自 $36\cdot4+8$。

## 时间换元和紧性

[`Flow`](../../LengthGrowth/LongChords/CommonClock.lean) 只用上界 $\|W\|_\infty\le MK^2$ 与 $L\le MK$ 构造这一阶段的数据。记 $E$ 为除以 $K^3$ 的弯曲能量，
$$
 \Delta=T+E(0)-E(T),\qquad Q(t)=\frac{t+E(0)-E(t)}{\Delta},\qquad S=Q^{-1}.
$$
验证 $0\le E\le M^2$、$\int_0^T d=E(0)-E(T)$ 以及 $S$ 的双向逆关系。[`Flow.sum` 和 `derivative`](../../LengthGrowth/LongChords/ClockSubsequence.lean) 给出
$$
 |S(x)-S(y)|+|E(S(x))-E(S(y))|=\Delta|x-y|,
 \qquad S'=\frac{\Delta}{1+d(S)}.
$$
`extraction` 同时提取 $S_j$ 和 $E_j\circ S_j$ 的一致收敛子列。`Clocks.scale`、`ac`、`affine`、`law` 得到极限 $\tau,m$ 的端点、绝对连续性及 $m'=\tau'-\Delta$。这里一直使用真实归一化能量。加上 $\epsilon^2 L/K$ 的弯曲坐标总量与它相差至多 $M\epsilon^2$。

## 仍需匹配的量

若物理时间能量 $U$ 在内部连续，在 $\tau'>0$ 的内部时刻几乎处处有 $U(\tau(x))=m(x)$，`Clocks.transfer` 给出物理时间内部紧区间的能量与逆时钟收敛。`Clocks.regime` 接入有限频率估计，`Clocks.dissipation` 在相位能量恒等式下证明对任意连续检验函数的实际耗散收敛。`Clocks.positions`、`uniform` 和 `regular` 把已知的公共时钟位置极限传回物理时间。这里的匹配和公共时钟位置极限是另需证明的输入。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.PhysicalConvergenceAudit`。本组 5 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 214 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/PhysicalConvergenceAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords` 中 1565 个声明，其中 1095 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
