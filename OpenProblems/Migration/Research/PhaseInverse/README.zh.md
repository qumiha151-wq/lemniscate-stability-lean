# 相位方程的两个主方向与共同右逆

[`phase_inverse`](../../Migration/Carrier/PhaseLinear/PhaseInverse.lean) 把第 9 节的三个估计应用到第 8 节相位律的实际线性化。假设周期相位曲线 $Y(t,a)$ 在目标闭时间段的两端各多出一小段光滑区间，且 $Z=Y_a$ 在扩大后的区间上不为零。结论允许相位曲线有任意转数，无须预先给定相位角。

## 为什么可以直接使用切向量

记 $\Phi(Z,J)=\overline J/(Z\overline Z^3)$。在实二维平面上，[`phase_on_frame`](../../Migration/Carrier/PhaseLinear/PhaseDirections.lean) 给出

$$
\Phi(Z,Zu)=|Z|^{-4}Z\overline u.
$$

于是 $Z$、$iZ$ 是特征值分别为 $+|Z|^{-4}$、$-|Z|^{-4}$ 的两个主方向。基底变换就是乘以 $Z$，逆变换是除以 $Z$。[`Tangent.diagonal`](../../Migration/Carrier/PhaseLinear/TangentFrame.lean) 在两分量复化空间验证了对角化条件。

[`Fits.linearized`](../../Migration/Carrier/PhaseLinear/PhaseAction.lean) 把该系统的时间导数减去空间作用，逐项还原为

$$
u_t-\Phi(Z,u_{aa})+
\Phi(Z,Z_a)\left(\frac{u_a}{Z}+3\overline{\frac{u_a}{Z}}\right).
$$

因此得到的是完整的宏观线性化，包含相位变化带来的一阶项。[`Fits.speed`](../../Migration/Carrier/PhaseLinear/AuxiliarySpeed.lean) 还将正速度与微观雅可比算子前的系数对应起来。

## 如何处理闭区间

[时间替换](../../Migration/Carrier/PhaseLinear/TimeExtension.lean)在目标区间上恒等，在外侧平滑地限制到稍大区间内。由此[延拓切向量](../../Migration/Carrier/PhaseLinear/RegularTangent.lean)并保留其空间导数。只延拓线性系数，无须让延拓后的曲线在区间外继续求解相位方程。

该定理使用固定的慢时间。还需把解传回长时间区间，并和微观问题中的两个平移分量相接。

## 接续证明

[从宏观时间回到物理时间](../DilationInverse/README.zh.md)验证时间缩放因子的两种抵消，包括可积输入的位移上界。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.PhaseLinear.PhaseInverseAudit`。本组 14 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 541 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/PhaseLinear/PhaseInverseAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.PhaseLinear` 中 119 个声明，其中 78 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
