# 偶频热解如何进入修正方程

[`even_height`、`even_slope`、`even_bend` 和 `even_ratio`](../../Migration/Carrier/ProfileConstruction/EvenProfiles.lean) 在同一个 Fourier 范数中控制两个偶频热解的和。高度、斜率、二阶导数与连续延拓的斜率商分别达到 `N^(-0.81)`、`N^(-0.615)`、`N^(-0.42)`、`N^(-0.42)`。乘以 `exp(−αt)` 后仍成立，其中 `0≤α≤1/2`。

`even_interior` 使用[同一截断](../PulseExtension/README.zh.md)。截断后，第二项的前三个空间阶都达到 `N^(-1.005)`，因此相加后达到脉冲区所需的 `N^(-1−3κ)`。

`even_ends` 把斜率写成正弦乘连续斜率商，再乘有界的 `sin q/R`。等式在转点本身成立。`even_sign` 直接用谐波相位证明任意空间阶的反射符号。

## 接续证明

[奇频热解与第一谐波](../OddProfiles/README.zh.md)保留常驻谐波，并验证其余项的加权界和局部消去。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.ProfileConstruction.EvenProfilesAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 213 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/ProfileConstruction/EvenProfilesAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.ProfileConstruction` 中 127 个声明，其中 89 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
