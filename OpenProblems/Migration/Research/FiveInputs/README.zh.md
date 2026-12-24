# 五项输入与连续的高低频分解

[`Source`、`encode_lines`、`upper_lines` 和 `lower_lines`](../../Migration/Carrier/SpectralData/FiveInputs.lean) 把连续频谱按五项数据分别存放在[完备空间](../FrequencySpace/README.zh.md)中。各项独立给出，五个归一化范数取最大值。

| 分量 | 权重 | 关于 $\pi/2$ 的反射 |
| --- | --- | --- |
| $G_0$ | $E_k$ | 偶 |
| $G_1$ | $\mu E_k$ | 偶 |
| $J_0$ | $E_k$ | 奇 |
| $J_1$ | $\mu E_k$ | 奇 |
| $P/R$ | $E_k$ | 偶 |

## 通往空间逆算子

`encode` 把五项数据放入 $R^{-1}$、常数和 $R$ 三组，未使用的位置恰为零。`encode_lines` 证明组装得到的空间数据随输入频率连续并满足全部振幅约束。

## 连续截断

令 $F=n^{0.74}$，取 $\chi=\min(1,\max(0,|\xi|/F-1))$。高频部分乘 $\chi$，低频部分乘 $1-\chi$。两者逐频相加恢复原权重，各自振幅都不增加。高频在 $|\xi|\le F$ 时为零，低频在 $|\xi|\ge 2F$ 时为零。过渡区不会产生频率跳跃，因而两者可以直接使用连续空间逆算子。

## 接续证明

[时间域的三行数据](../PhysicalData/README.zh.md)验证三行数据的时间域公式、复线性及高低频逐点重组。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.SpectralData.FiveInputsAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 170 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/SpectralData/FiveInputsAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.SpectralData` 中 128 个声明，其中 67 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
