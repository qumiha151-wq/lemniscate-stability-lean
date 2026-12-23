# 非线性修正的有限差分公式

[`Site.height_iff`、`Site.middle_identity` 和 `Site.mass_identity`](../../Migration/Carrier/Correction/CorrectionData.lean) 给出式（4.15）到（4.17）的逐点代数恒等式。约定 $\epsilon=\exp(t/2)$，修正用 $Y,B,A_0,r,U$ 表示，其中 $B-A_0=sr$。高度公式直接使用连续场 $r$，在 $s=0$ 也成立。质量被拆为脉冲质量、脉冲余项、固定谐波平方及带权的线性项和余项。

## 两个状态就足以计算质量差

令 $D_i=\sqrt{1+2b_i}>0$，$S_i=s^2+z_i^2$，$M=s^2+d^2c^2$，$\Delta$ 表示两个修正的差。[`Site.excess_diff`](../../Migration/Carrier/Correction/Polarization.lean) 证明
$$
 \Delta P=\left(\frac{S_1+S_2}{D_1+D_2}-M\right)\Delta B+
 \left(\frac{D_1+D_2}{2}(z_1+z_2)-2dc\right)\Delta Y'.
$$
只需把乘积差对称地拆开，使用 $(D_1-D_2)(D_1+D_2)=2\epsilon\Delta B$。这样省去沿修正线段的积分。`Site.coeffB` 和 `Site.coeffY` 将两个系数写成含 $D_i-1$ 或 $z_i-dc$ 的和，在参考状态同时为零。

`Site.height_diff` 和 `Site.middle_diff` 也消去了差分中的 $1/\epsilon$。这些等式用于估计修正映射。要得到[切换结论](../TerminalTarget/README.zh.md)，还需在相应的函数空间中控制乘积并求解方程。

## 接续证明

[真实脉冲的质量与通量恒等式](../PulseIdentities/README.zh.md)核对脉冲原始定义、转弯处的零值及时间积分的左导数。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Correction.PolarizationAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 115 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Correction/PolarizationAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Correction` 中 223 个声明，其中 120 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
