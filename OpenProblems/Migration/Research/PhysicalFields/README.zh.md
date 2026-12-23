# 代入实际角变量后的高度和通量

[`Diagonal.sample_q`](../../Migration/Carrier/WaveFlow/MovingEvaluation.lean) 验证沿 $\theta=nq$ 取值时的链式法则。若 $f(q)=F(q,nq)$，则
$$
 f'(q)=n F_\theta(q,nq)+F_q(q,nq).
$$
`jet_operator` 对带权波形空间的整个单位球估计取值误差，因而快变量的取值算子在算子范数下可微。`jet_operator_smooth` 将结论推广到任意阶。`sample_smooth` 说明在移动点取值仍然光滑。

## 原角变量里的三条恒等式

[`Patch.height_q` 和 `Patch.slope_q`](../../Migration/Carrier/WaveFlow/PhysicalFields.lean) 处理 $n\ge1$、$r=n^2t$、$t\le0$ 的波列。令 $s=\sin q$，在 $s\ne0$ 且 $\beta=\cos q/s$ 于邻域内成立的位置，取 $y_p=n^{-1}sY$。用[归一化斜率和曲率](../CorrectedFields/README.zh.md)表示，
$$
 y_p'=z_p=s p,\qquad z_p'=n s Q.
$$

令 $b_p=B$，$D_p=\sqrt{1+2b_p}$，$I_p=n s^2 J$。`Positive.strain_q` 和 `Positive.physical_ratio` 给出
$$
 (s^2 b_p)'=\frac{I_p}{1+V},\qquad
 D_p(s^2+z_p^2)-s^2=s^2V.
$$
`Positive.flux_q` 还计算了 $I_p'$，用于下一步的密度积分。

## 接续证明

[式（4.6）的高度残差与密度积分](../IntegratedMass/README.zh.md)给出内部波形在原时间中的高度与积分密度误差界。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.WaveFlow.PhysicalFieldsAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 49 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/WaveFlow/PhysicalFieldsAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.WaveFlow` 中 1149 个声明，其中 871 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
