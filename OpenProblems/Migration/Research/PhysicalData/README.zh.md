# 五个频谱怎样成为时间域中的三行数据

[`Window.realize_force` 和 `force_partition`](../../Migration/Carrier/SpectralData/PhysicalData.lean) 对[五项输入](../FiveInputs/README.zh.md)证明逐点公式。取 $n\ge2$ 和 $k\ge2$。对全频、连续高频和连续低频三个窗口，先将五个分量分别逆变换，记为 $g_0,g_1,j_0,j_1,p$，再取 $R(t,q)=|\sin q|+d(t)$。

$$
 G=R^{-1}g_0+g_1,\quad J=j_0+Rj_1,\quad P=Rp.
$$

在厚度为正时，右端恰好等于把当时的厚度代入空间求解器的输入之后，对输入频率积分的结果。三个等式对每个时刻和每个角度成立。

## 为什么可以分段求解

每个窗口中的五个频谱都绝对可积。高、低频分别组装再相加，逐点等于全频输入。`Window.force_add` 和 `force_smul` 还证明组装对原五项输入是复线性的。这样，只需将两部分的求解误差送回五项数据，无需额外修正分频引起的误差。

## 接续证明

[高频误差回到原输入空间](../HighResidual/README.zh.md)给出五项误差的唯一指定频谱、统一范数界和对应的三行方程。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.SpectralData.PhysicalDataAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 171 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/SpectralData/PhysicalDataAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.SpectralData` 中 170 个声明，其中 99 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
