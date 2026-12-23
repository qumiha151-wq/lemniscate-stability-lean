# 任意角宽下的偶热解傅里叶界

[`Decay.global`](../../Migration/Carrier/EvenHeat/EvenGlobalSpectrum.lean) 统一处理式（4.10）的全局估计。设 $N\ge2$、$\rho>0$ 且 $N\rho\ge1$，$J\ge K\ge1$，$0\le\alpha\le1/2$。若初值的[余弦系数](../EvenReconstruction/README.zh.md)满足
$$
 (1+\rho\omega_i)^{2K+4}|a_i|\le A\rho ,
$$
则对乘上 $e^{-\alpha t}$ 的[偶热解](../EvenTurns/README.zh.md)，时间频谱的统一包络常数依次为

| 场 | 上界 |
| --- | --- |
| $U$ | $C_J A$ |
| $U_q$ | $C_J A/\rho$ |
| $U_{qq}$ 以及 $U_q/\sin q$ | $C_J A/\rho^2$ |

## 求和为何没有额外损失

各个模态使用 $\rho/(1+\rho\omega_i)^2$ 作为可和上界。`shell_sum` 通过相邻两项之差证明该级数至多为一。`Decay.spatial` 还允许任意固定的空间阶数 $a$ 与时间阶数 $j$，此时系数衰减阶数需达到 $2j+a+2K+2$，所得上界为 $C_J A/\rho^{2j+a}$，并要求 $j+K\le J$。

本定理明确列出所用的系数假设，具体初值需要分别验证该假设。

## 接续证明

[偶热解的局部宽度增益](../EvenOffTurns/README.zh.md)证明四阶差分足以同时控制三项，也给出适用于更高空间阶数的公式。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.EvenHeat.EvenGlobalSpectrumAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 29 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/EvenHeat/EvenGlobalSpectrumAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.EvenHeat` 中 189 个声明，其中 153 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
