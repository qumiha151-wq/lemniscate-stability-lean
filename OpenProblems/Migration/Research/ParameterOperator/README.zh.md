# 只含四个标量系数的算子

[`pencil_affine` 和 `inverse_smooth`](../../Migration/Carrier/MovingDensity/ParameterOperator.lean) 在[公共定义域](../FixedDomain/README.zh.md)上写出三行算子。记 $\beta=b_q+2cr$ 和 $M=s^2+d^2c^2$。三行分别为
$$
 z_q+(\omega+1)y-2dr,\qquad M\beta-I,\qquad
 \omega^{-1}I_q-Mb-2dc z .
$$
令其等于 $(G,J,P)$，就得到保留连续商的方程。每行的反射性与数据空间一致。

## 参数依赖

整个算子有精确表达式
$$
 A_0+dA_1+d^2A_2+\omega A_3+\omega^{-1}A_4,
$$
五个有界线性算子固定不变。改变厚度时无需反复求 $1/M$ 的导数。Lean 验证了在 $\omega\ne0$ 且算子可逆的参数点，逆算子关于两个复参数光滑。可逆性由原方程的存在唯一性另行核对。

## 接续证明

[公共空间上的双射](../DomainEquivalence/README.zh.md)证明两侧逆及整个允许范围内的参数光滑性。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.MovingDensity.ParameterOperatorAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 28 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/MovingDensity/ParameterOperatorAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.MovingDensity` 中 224 个声明，其中 123 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
