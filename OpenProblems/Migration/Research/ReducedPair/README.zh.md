# 低频只需已有的周期逆

[`Params.reference`、`Split.Five.middle`、`Split.Five.excess` 和 `initial_deriv`](../../Migration/Carrier/MovingDensity/ReducedPair.lean) 给出原稿 `3.4 的另一种构造。仍然先取
$$
 G^0=0,\qquad J^0=J_0+|\sin q|J_1,\qquad P^0=|\sin q|P_1 .
$$
只用[已经验证的周期逆](../DomainEquivalence/README.zh.md)解这组三行方程。从任意允许的正厚度解提取 [`core` 和 `stream`](../CommonMass/README.zh.md)，得到同一基准质量 $H_0=\mathrm{core}+P^0$ 及通量 $I_0=\omega\,\mathrm{stream}$。它们具有所需的周期和反射性，且 $I_0'=\omega H_0$。这就省去了额外的零厚度边值问题和重新积分通量的步骤。

## 可以换掉高度而保留密度

记周期解为 $y,z,b,r,I$，用 $s=\sin q,c=\cos q,L=z(0)+db(0)$。保留 $b,r$，用 $I_0$ 作通量。高度斜率可以另取任意 $Z$。实际数据满足
$$
 M(b_q+2cr)=I_0+J+d\{\omega(cy+scL)-J_1\},
$$
$$
 Mb+2dcZ+P=H_0+d\{\cos(2q)L-cz-sy+P_1\}+2dcZ .
$$
所有等式在转弯点仍然成立。两处误差都有一个显式的厚度因子。新高度由第一行另解，质量误差还要在时间合成后修正。

## 接续证明

[低频两个误差的全阶估计](../LowSymbolBounds/README.zh.md)在整个低频带证明两个误差的任意阶估计，无需厚度下限。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.MovingDensity.ReducedPairAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 147 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/MovingDensity/ReducedPairAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.MovingDensity` 中 612 个声明，其中 409 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
