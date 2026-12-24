# 解范数的十一个分量

[`Solution`、`Records` 和 `split_slices`](../../Migration/Carrier/SpectralData/SolutionCoordinates.lean) 在同一个完备空间中记录第 3 节式 (3.4) 的各项。高度用 $E_k/\mu$，斜率、$Rb$、$da$ 用 $E_k$，而 $a=b(0)$ 用 $\mu E_k$。其余三项分别由两个频谱组成。

## 一个拆分公式

固定输入频率和厚度，令 $W=1+\mu R$。对一个归一化输出 $V$，把 $V$ 和 $\mu V$ 分开记录。两者分别对应 $E_k$ 和 $\mu E_k$。

| 需要恢复的量 | $V$ | 合并方式 |
| --- | --- | --- |
| $y''$ | $Ry''/W$ | $R^{-1}V+\mu V$ |
| $I$ | $I/W$ | $V+R\mu V$ |
| $R^2r$ | $R^2r/W$ | $V+R\mu V$ |

$\mu$ 指输入频率的权重，必须在合成之前使用。三组共六项，加上前五项，得到十一项。

`split_slices` 证明两套空间逆算子的全部分量满足所需的厚度导数估计。`inspect_parity` 和 `inspect_linear` 给出反射符号及复线性。这里只用到[空间归一化估计](../NormalizedSymbol/README.zh.md)和[频谱空间](../FrequencySpace/README.zh.md)的表示，合成后各项仍需满足 `Records` 中的逐点关系。

## 接续证明

[高频近似右逆的联合定理](../HighSolutionOperator/README.zh.md)证明十一个分量逐点恢复同一个状态，并得到高频解算子和误差算子的联合定理。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.SpectralData.SolutionCoordinatesAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 174 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/SpectralData/SolutionCoordinatesAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.SpectralData` 中 444 个声明，其中 294 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
