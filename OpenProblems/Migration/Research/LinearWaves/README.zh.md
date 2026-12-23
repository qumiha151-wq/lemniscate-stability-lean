# 三种线性演化的共同解算子

给定衰减路径空间中的任意强迫 $f$，[`Law.equation`](../../Migration/Carrier/WaveFlow/LinearWaves.lean) 构造 $u$ 并证明它在 $t>0$ 满足下表中的方程。每个方程还可以逐项取任意阶空间导数。这里 `reverse` 的时间是相位问题原时间的相反数。

| 算子 | 方程 | 选取条件 |
| --- | --- | --- |
| `heat` | $u_t-u_{xx}=f$ | 初值为空间常数，末端衰减 |
| `reverse` | $u_t+u_{xx}=f$ | 末端衰减 |
| `beam` | $u_t+u_{xxxx}=f$ | 初值为空间常数，末端衰减 |

## 估计和零频

[`Law.lift_bound`、`Law.lift_view`](../../Migration/Carrier/WaveFlow/SignedEvolution.lean) 证明从强迫到解的第 $j$ 阶空间导数的算子范数至多为 $2$。这里 $0\le j\le2$，四阶方程则可取至 $4$。证明将时间衰减权吸收到频率中，按平移后频率的正负选择初值积分或尾积分。

在零频，平移后的频率一律为 $-1/2$。因此正向方程的解在 $t=0$ 仍保有一个空间常数。`Law.initial` 和 `Law.start_flat` 证明减去它即可得到零初值，且空间导数保持不变。这个常数决定图像的最终平移。

## 接续证明

[半直线上的非线性周期图像](../PeriodicGraph/README.zh.md)由解析隐函数定理解出图像，并验证散度和曲率两种形式。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.WaveFlow.LinearWavesAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 19 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/WaveFlow/LinearWavesAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.WaveFlow` 中 224 个声明，其中 173 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
