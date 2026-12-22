# 联合振幅级数的完备空间与线性解

将离开驻波的时间因子归一化为 $0<r\le 1$。高阶修正写作 $r^2\sum_{m\ge 0}r^m u_m(x)$。[上一页](../ClassicalInverse/README.zh.md)的逆逐项作用在 $u_m$ 上，时间导数对应 $(m+2)\lambda$。

## 控制整个级数

[AmplitudeRows](../../Migration/Carrier/Departure/AmplitudeRows.lean) 用空间 Fourier 系数和定义每一行的范数，再对振幅次数求和。对 $f=\sum r^m f_m$，使用

$$
\|f\|_j=\sum_{m\ge0}\sum_{q\in\mathbb Z}(1+|q|)^j|\widehat f_m(q)|.
$$

只需知道正振幅上的函数值，就能由 `Rows.unique` 恢复全部振幅系数。[AmplitudeAlgebra](../../Migration/Carrier/Departure/AmplitudeAlgebra.lean) 将有限范数函数与完备序列空间等距对应。乘法满足 $\|fg\|_j\le\|f\|_j\|g\|_j$，取共轭保持范数，取实部不增加范数。

## 一次求解所有高阶项

[`state_equation`](../../Migration/Carrier/Departure/SeriesResponse.lean) 证明逐阶右逆所得的六个实级数在求和后仍满足线性方程。六项依次对应位移、前四阶空间导数和物理时间导数，已提取公共因子 $r^2$。`state_limits` 和 `state_difference` 控制解及两次求解的差，常数只依赖于空间权阶和驻波。

这里验证的是级数方程与范数估计。把各级数辨认为实际演化的导数、构造非线性解还需要额外步骤。

## 接续证明

[单周期不稳定方向上的收敛展开](../UnstableExpansion/README.zh.md)在联合级数空间内通过一次收缩解出六个级数的非线性方程。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Departure.SeriesResponseAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 690 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Departure/SeriesResponseAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Departure` 中 216 个声明，其中 171 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
