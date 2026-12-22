# 双向换基恒等式与周期投影

[`CellBasis.analyze_synth` 和 `CellBasis.synth_analyze`](../../Migration/Carrier/Frequency/CoefficientInverses.lean) 对[完整特征基](../CompleteJacobi/README.zh.md)和任意复 Banach 空间值系数证明两个复合都等于恒等映射。非负整数阶权重下的有界性见[双向估计](../JacobiSystem/README.zh.md)。[双重级数](../../Migration/Carrier/Frequency/BasisReturn.lean)的绝对收敛保证换序合法。

## 周期投影 $Q_0$

对 $\xi=0$，在特征基中将 $\mu_i=0$ 对应的坐标置零，再转回傅里叶基。该操作[有界且幂等](../../Migration/Carrier/Frequency/BoundedProjection.lean)，范数上界为 $2C_k^2$，其中 $C_k$ 是正向估计中的常数。

对于连续周期输入，Lean 还证明了如下三个识别结果。

* [`project0_cf`](../../Migration/Carrier/Frequency/BoundedProjection.lean) 将频域投影识别为实部、虚部分别应用原来的 [`remove`](../../Migration/Carrier/MassProjection.lean)。利用 [`analyze_pairing`](../../Migration/Carrier/Frequency/CellPairing.lean) 的积分表达，证明中无需假设输入的傅里叶级数绝对收敛。
* [`project0_fixed`](../../Migration/Carrier/Frequency/PeriodicProjection.lean) 表明不变的恰是实部、虚部都与 $t_y,t_x$ 正交的函数。
* [`project0_kernel`](../../Migration/Carrier/Frequency/PeriodicProjection.lean) 表明被消去的恰是两个平移方向的复线性组合。[周期零特征空间的识别](../../Migration/Carrier/Frequency/TranslationKernel.lean)双向成立。

这些结论使周期支的投影和前面几何计算中的平移矩一致。式 (10.8) 还需要时间积分和慢变量估计。

## 接续证明

[用紧参数区间统一估计时间核](../Propagator/README.zh.md)给出式 (10.8) 所需的衰减估计。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Frequency.PeriodicProjectionAudit`。本组 10 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 104 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Frequency/PeriodicProjectionAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Frequency` 中 589 个声明，其中 426 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
