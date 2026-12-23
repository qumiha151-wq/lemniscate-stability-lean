# 材料周期归一化后的精确时间因子

[`Material.normalized_clock`](../../Migration/Carrier/MaterialPhase/MaterialRate.lean) 允许把任意固定的材料周期归一为 $2\pi$。设 $p>0$ 是材料标签的归一化系数，$R>0$ 是几何伸缩因子，
$$
 a_q=pm,\qquad Q_a=(pm(t,Q))^{-1},\qquad Y(a)=R X(t,Q(a)).
$$
当 $p=1$ 时就是原稿未归一化的标签。

## 空间导数和材料速度

直接求导并用 $m=D|X_q|^2$ 消去质量，得到
$$
 Y_a=\frac{R}{pm}X_q,\qquad
 \frac{1}{\overline{Y_a}}=\frac pR D X_q .
$$
右端正是[向量应力](../AngularStress/README.zh.md)乘固定系数。因此
$$
 \frac{R^4}{p^2}\operatorname{phaseRate}(Y_a,Y_{aa})
 =R(X_t+\alpha X-\beta X_q).
$$
如果 $R_t=\alpha R$ 且固定标签时 $Q_t=-\beta$，右侧就是 $\partial_t Y$。这给出了转换到物理时间的导数 $T_t=R^4/p^2$。归一化时的 $p^2$ 来自两次材料空间求导与速度模长因子的合并。

## 接续证明

[材料周期为什么与时间无关](../ConservedPeriod/README.zh.md)由质量和通量的共同方程证明材料周期守恒。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.MaterialPhase.MaterialRateAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 164 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/MaterialPhase/MaterialRateAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.MaterialPhase` 中 117 个声明，其中 96 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
