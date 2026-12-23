# 转数如何控制长度和时间

令 $P=2\pi$，$\psi(t,x)=mx+f(t,x)$，其中 $f$ 对 $x$ 周期。记 $R$ 为曲线长除以 $P$，$\tau$ 为归一化时间，$s=\int_0^\tau R^4\,du$ 为物理时间。

[`angle_energy`](../../Migration/Carrier/Ordinary/FullAngle.lean) 给出精确分解
$$
 A=\int_0^P\psi_x^2\,dx=\int_0^P f_x^2\,dx+P m^2.
$$
交叉项由周期性消失。高阶导数完全由 $f$ 决定。

[`Pathway.bending_rate`](../../Migration/Carrier/Ordinary/AngularDissipation.lean) 证明
$$
 \frac{d}{d\tau}\frac A R=-\frac2R\int_0^P(\psi_{xxx}+\psi_x^3/2)^2\,dx.
$$
只需正阶空间导数在两端匹配。对时间求导时，对称配对允许把全部空间导数放在另一因子上。

## 当 $|m|\ge 1$ 时

若 $A(0)/R(0)\le E$ 且 $E>0$，[`Pathway.radius_lower`、`Pathway.radius_upper` 和 `Pathway.clock_lower`](../../Migration/Carrier/Ordinary/WoundLength.lean) 给出
$$
 \frac1E\le R(\tau)\le R(0)+\frac{E^3}{P}s(\tau),\qquad
 \tau\le E^4s(\tau).
$$
下界只用转数。上界的关键是 `slope_young`。因为 $A\ge1$，可以把 $A m^2$ 吸收到 $A^2 Pm^2$ 中。由此得到
$$
 \frac12\int_0^P\psi_x^4\,dx\le A^3+\int_0^P\psi_{xx}^2\,dx .
$$
因此平均应力至少为 $-A^3/P$，物理时间下的长度增长率得到控制。以上估计在解的已有区间上成立。

## 接续证明

[二阶能量与重启范数](../WoundSpectrum/README.zh.md)由一阶能量推出二阶能量及重启范数的界。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Ordinary.WoundLengthAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 398 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Ordinary/WoundLengthAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Ordinary` 中 113 个声明，其中 92 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
