# 二阶能量与重启范数

对完整角度 $\psi=mx+f$，写 $A=\int\psi_x^2$、$Y=\int f_{xx}^2$。本页各积分都取在一个周期上。设
$$
 1+8A+2m^4\le B
$$
在所考察的时间段上成立。实数 $m$ 可以为零。

[`point_sq` 与 `point_four`](../../Migration/Carrier/Ordinary/AngularPrimitive.lean) 从周期部分的插值估计得到
$$
 \psi_x^2\le B+Y,\qquad \psi_x^4\le4B(1+Y).
$$
常数项 $1$ 允许 $f$ 为常数且 $m\ne0$。同一文件还控制去均值应力的原函数。

[`wound_forcing` 与 `Pathway.second_bound`](../../Migration/Carrier/Ordinary/AngularThreshold.lean) 把归一化方程写成 $f_\tau=-f_{xxxx}+N$，证明
$$
 \int N^2\le 256B^5(1+Y)^2,\qquad
 Y(\tau)\le\max\{Y(0),1024B^7\}.
$$
关键是四阶耗散控制 $Y^3/B^2$。超过阈值时，它足以压住右端的二次增长。

[`Pathway.spectral_bound`](../../Migration/Carrier/Ordinary/WoundSpectrum.lean) 进一步控制周期部分的重启范数 $\sum_n(1+n^2)|\widehat f_n|$。零频项至多随归一化时间线性增长，非零频项的增量由可求和的 $1/n^2$ 控制。

## 接续证明

[所有整数转数的角度延拓](../AngularHorizon/README.zh.md)统一处理零转数与非零转数的角度延拓。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Ordinary.WoundSpectrumAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 401 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Ordinary/WoundSpectrumAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Ordinary` 中 129 个声明，其中 107 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
