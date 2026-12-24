# 低频误差算子

[`field_jet`、`low_equation` 和 `low_error_operator`](../../Migration/Carrier/LowMass/LowErrorMap.lean) 将八个空间分量放回同一个状态空间，验证周期性、反射条件、零点关系和四对空间导数。三个方程在这个状态上同时成立。

所有误差由同一复线性算子 `E₋` 给出，定义域与值域都是原问题的五分量输入空间。`small_eventually` 保证对充分大的 `N` 有 `‖E₋‖ ≤ N^(−1/100)`。此处右端为低频截断加上误差，仍需和高频部分一起消去误差。

## 接续证明

[低频近似右逆](../LowSolutionOperator/README.zh.md)构造低频解算子与误差算子，统一验证输出范数和三行方程。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.LowMass.LowErrorMapAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 186 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/LowMass/LowErrorMapAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.LowMass` 中 210 个声明，其中 150 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
