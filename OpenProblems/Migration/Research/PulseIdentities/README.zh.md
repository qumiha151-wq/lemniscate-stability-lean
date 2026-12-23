# 真实脉冲的质量与通量恒等式

[`Input.root` 和 `Input.mass`](../../Migration/Carrier/Correction/PulseIdentities.lean) 使用脉冲的实际定义，证明
$$
 D_p=\frac{1+V}{1+(z_p/s)^2}>0,\qquad
 D_p^2=1+2b_p,\qquad D_p(s^2+z_p^2)=s^2(1+V).
$$
在转弯点，脉冲各项在邻域内恒为零，$D_p=1$。因此最后一个等式在那里也成立。

## 同一个通量进入两条方程

`Input.middle` 证明
$$
 (s^2 b_p)'=\frac{s^2}{D_p(s^2+z_p^2)}I_p.
$$
在 $s=0$ 时单独用 $I_p=0$，等式两侧都是零，右侧取连续值。`Input.integrated_flux` 则给出
$$
 \partial_t\bigl[D_p(s^2+z_p^2)+P_p\bigr]=I_p'.
$$
先由真实脉冲的级数证明 $I_p'$ 在过去时间连续且可积，再对以负无穷为下限的积分求导。时间导数取在闭半轴上，包含切换时刻的左导数。这正是[修正恒等式](../Polarization/README.zh.md)中消去脉冲质量所需的关系。

## 接续证明

[背景高度、斜率和质量的共同方程](../BackgroundSystem/README.zh.md)统一各项的输入并验证时间、空间和转弯处的导数。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Correction.PulseIdentitiesAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 116 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Correction/PulseIdentitiesAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Correction` 中 247 个声明，其中 144 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
