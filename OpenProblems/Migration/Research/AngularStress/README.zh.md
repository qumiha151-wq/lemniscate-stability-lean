# 向量应力与材料速度

[`Chart.Sound.vector_law`](../../Migration/Carrier/MaterialPhase/AngularStress.lean) 把[转弯处也成立的导数公式](../TurnRegularity/README.zh.md)代入原方程。设 $X=(\cos q,y)$，$\alpha=1+2a$，$\beta=I/m$，则
$$
 X_t+\alpha X-\beta X_q=-D\,\partial_q(DX_q).
$$
其中 $m=D|X_q|^2$ 严格为正，因此 $X_q$ 处处非零。水平分量用 $b-a=\sin(q)r$，竖直分量直接用高度方程。

## 倒数形式的材料速度

把平面向量视为复数。若 $z$ 为材料切向量，记 $w=1/\overline z$。`stress_rate` 证明，在 $z\ne0$ 处只需知道 $w$ 的导数，就能计算[原材料方程使用的速度](../../Migration/Carrier/PointwiseDefect.lean)
$$
 \frac{\overline{z'}}{z\,\overline z^{\,3}}=-|w|^2w'.
$$
倒数共轭变换连续做两次就回到原向量。对第二次变换求导即得此式，避免直接展开反参数化的二阶导数。

## 接续证明

[材料周期归一化后的精确时间因子](../MaterialRate/README.zh.md)推出归一化标签下的材料切向量、应力和时间因子。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.MaterialPhase.AngularStressAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 163 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/MaterialPhase/AngularStressAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.MaterialPhase` 中 78 个声明，其中 62 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
