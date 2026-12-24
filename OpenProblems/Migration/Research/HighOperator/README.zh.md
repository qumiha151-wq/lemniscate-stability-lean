# 高频误差是原空间上的小线性算子

[`high_operator`](../../Migration/Carrier/SpectralData/HighOperator.lean) 把[五个分量上的误差](../HighResidual/README.zh.md)合成一个有界复线性算子。对 $k\ge2$、$J\ge k+55$ 及固定的厚度控制常数，当 $n$ 充分大时，每条容许的厚度曲线都给出

$$
 T_+:\mathcal D\longrightarrow\mathcal D,\qquad
 \|T_+\|\le n^{-0.01},
$$

其中 $\mathcal D$ 是[五项输入的完备空间](../FiveInputs/README.zh.md)。对所有输入 $u$，高频解在三行方程中的右端为 $F_+(u)+F(T_+u)$。误差算子的值保留所有输出频率。

## 线性从哪里来

先用傅里叶反演证明连续可积的密度由其逆变换唯一确定。`Trace.linear` 因而可以从逐时刻等式推出频谱等式。这个论证同时适用于随时间变化的空间解和实际半径乘子。

空间逆算子对输入线性。利用上述唯一性与[频率差恒等式](../ShiftedTime/README.zh.md)，两项修正频谱对输入线性。最后，归一化表示的唯一性把等式传回 $\mathcal D$，已有的逐输入估计直接给出算子范数界。

## 接续证明

[解范数的十一个分量](../SolutionCoordinates/README.zh.md)给出统一拆分公式，证明全部分量的逐频厚度导数界、反射性和复线性。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.SpectralData.HighOperatorAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 173 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/SpectralData/HighOperatorAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.SpectralData` 中 258 个声明，其中 167 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
