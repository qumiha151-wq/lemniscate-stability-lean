# 宏观右逆与实际法向主项

[`trajectory_clocks`](../../Migration/Carrier/PhaseLinear/ExactTranslation.lean) 让同一个宏观右逆适用于所有非零小参数 $e$ 的物理时间区间。取 $e=1/n$，$\sigma=\kappa e^2$，$t=\sigma\tau$，$a=ex$。对慢变量位移 $W$，物理位移为

$$
U(\tau,x)=\sigma^{-1} W(t,a).
$$

[`field_t`、`field_xx`、`space_excess` 和 `time_excess`](../../Migration/Carrier/PhaseLinear/NormalReduction.lean) 给出

$$
U_\tau=W_t,\qquad
\partial_x^{k+2} U = \kappa^{-1}e^k\partial_a^{k+2}W,\qquad
\partial_\tau\partial_x^k U=e^k\partial_t\partial_a^k W.
$$

## 两个平移分量逐点还原

[`principal_input` 和 `Tangent.Fits.physical`](../../Migration/Carrier/PhaseLinear/NormalReduction.lean) 将[法向线性化](../../Migration/Carrier/PhysicalLinearization.lean)中的水平主项逐点写成

$$
N_0(x)\cdot\left(\frac{\mathcal L_Y W(t,a)}{Y_a(t,a)}\right).
$$

这里 $\mathcal L_Y$ 是完整相位律的导数。对任意两个平移系数 $f$，把宏观方程右端选作 $Y_a f$，[`Source.realizes`](../../Migration/Carrier/PhaseLinear/TranslationSource.lean) 得到的主项就是 $N_0(x)\cdot f$，覆盖整个平移轮廓。[`Source.agrees`](../../Migration/Carrier/PhaseLinear/TranslationSource.lean) 证明右端在两种时间空间的选取一致。

高阶导数公式给出小参数的幂次。要得到长周期估计，还需从微观投影提取两个平移系数，并用频率权重控制慢变量的高阶导数。

## 接续证明

[两个固定频率恢复全部平移分量](../TranslationInput/README.zh.md)从被投影去掉的部分读取两个固定频率，恢复所有平移系数。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.PhaseLinear.TranslationSourceAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 552 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/PhaseLinear/TranslationSourceAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.PhaseLinear` 中 310 个声明，其中 222 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
