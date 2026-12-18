# 闭曲线在自由弹性流下可以整体越线

同一条光滑闭浸入在初始时刻的高度处处至少为 $1/100$，在某个正时刻处处低于 $-1/1000$。附近的一整个 $C^4$ 邻域也能迁移。这是存在性结论。本证明不要求初始曲线嵌入，也不推出每条闭曲线都会迁移。

| 结论 | 对应 Lean 定理 |
| --- | --- |
| 参考轨道的 454 段连续衔接 | [`Verification.whole`](Chain.lean) |
| 全时解和两个明确的高度界 | [`Verification.migration`](Chain.lean) |
| 物理时间的纯法向解 | [`Verification.Free.free_normal_migration`](Free.lean) |
| 邻域内每个光滑初值的纯法向迁移解 | [`Verification.Free.free_open`](Free.lean) |

[正长度惩罚](../../PenalizedMigration/KernelReplay/README.zh.md)在另一目录，有自己的三个最终定理。两个问题共用参考轨道。关于参考曲线、解的定义和从解析估计到光滑解的证明，见[初值](../Migration/SeedFinal.lean)、[单段与拼接](../Research/UnforcedFlow/Continuation/Assembly.zh.md)、[纯法向解](../../PenalizedMigration/PenalizedMigration/ChargeProof.lean)和[邻域定理](../../PenalizedMigration/Research/OpenMigration/README.zh.md)。

## 证明怎样减少数值依赖

[解析估计](Methods.zh.md)把漂移控制归结为切角的一阶和三阶导数，结合精确的有限和与余项界。每段中，计算程序只提供候选整数和证明项。Lean 内核检查这些项是否证明给出的等式。每段的几何和误差条件再用 `decide +kernel` 验证。最后在 [Ends.lean](Ends.lean) 核实两端，用 [Chain.lean](Chain.lean) 中的等式把相邻的证书接在一起。输入编号与物理时间反向，时间第零段取 `C453`。

[核对记录](verification.json)包含 16 个通用模块和 484 个实例及入口源文件的 SHA-256、每次检查的时间、对象和日志的摘要，以及最后的公理报告。454 个 `certified` 定理只列出 `propext`。所有 454 个 `edge`、端点、拼接及两问题最终结论只列出 `propext`、`Classical.choice` 和 `Quot.sound`。旧的[原生求值版](../Native/README.zh.md)保留作比较。新证明不引用其中的 908 个原生判定公理，仍需有限区间计算。

为控制存储量，[生成器](generate.py)从二进制表和原有 Lean 文件提取**数据**，逐段写出完整的 `Certificate000.lean` 至 `Certificate453.lean` 和 25 个 `Support*.lean`。生成文件在 `.check/rolling/portable` 下。默认模式下，Lean 检查每个数值文件后只保存其公开接口，见 [Mix.lean](Mix.lean)。辅助程序用 Lean 自己的导入函数读取公开接口与常规模块，再以信任级别 0 合并，逐一检查拼接和最终声明。加载接口不能代替从源码验证各段。请从可信源码开始，勿导入未验证的外部对象。

## 从源码复核

使用源代码分支的 `OpenProblems` 目录、Lean 4.33.1、项目锁定的 Mathlib 和 Python 3.11 或更高版本。输入转换在本机使用 NumPy 2.3.5 和 gmpy2 2.3.2。另取[固定版本的数据分片](https://github.com/qumiha151-wq/lemniscate-stability-lean/tree/b71107ff268b22559f03efbcb6beccc03d5a1253/OpenProblems/Migration/Inputs)，在分片目录运行 `python recover.py`。得到的 `Migration-Angle-Inputs.zip` 有 332027336 字节，SHA-256 应为

```text
f5a3838cc80a0fb3a9dc64c1c0b637158605fde638cdde34548a62be3702a6b0
```

从 `OpenProblems/PenalizedMigration` 执行下列命令，把文件名改为压缩包的实际位置。两个问题都用到该 Lake 工程中的材料坐标定理。仅执行 `lake build` 不会运行任何实例。

```sh
lake build PenalizedMigration.BasinAnswer Migration.Rolling.Boundaries Migration.Rolling.Producer Migration.Rolling.Large
lake env python ../Migration/KernelReplay/verify.py --zip /path/to/Migration-Angle-Inputs.zip
```

[脚本](verify.py)先调用旧版程序的 `--prepare-only` 模式，核对 3180 个二进制输入，随后执行新证明。输入已经准备好时可省略 `--zip`。以下参数供选择。

| 参数 | 作用 |
| --- | --- |
| `--one 453` | 只验证一个较小实例和所在的边界组。此项不证明整条轨道 |
| `--problem reference` | 验证拼接和自由参考轨道 |
| `--problem free` | 再证明自由流的纯法向及邻域结论 |
| `--problem penalized` | 用相同参考轨道证明正惩罚目录的三个结论 |
| `--resume` | 仅限恢复自己在同一工具链、相同依赖下中断的可信检查。会核对源文件、对象和日志摘要 |
| `--generate-only` | 只生成实例并核对源文件摘要，不作 Lean 验证 |
| `--ordinary` | 保留完整的私有对象。此备用路径需要更多存储，本记录使用默认模式 |

本机逐段检查用时合计约 12.7 小时，最大的数值进程观测到约 9.34 GiB 内存。25 个边界组和端点约需另半小时。实际耗时随机器、存储和并发而变。准备数 GB 的临时空间，另留出数据解压、工具链和 Mathlib 的空间。复核时还逐字节比对了重生成的数值文件和实际检查过的文件，独立重跑了一个小实例，并通过可信缓存模式重新检查了最后的合并步骤。

## English summary

The free-flow witness migrates across a fixed line. The reference solution has explicit height margins. Purely normal migration holds on a neighbourhood of the seed. See [Free.lean](Free.lean) for those statements and the [separate penalty problem](../../PenalizedMigration/KernelReplay/Penalized.lean) for the scaling theorem. All seven audited top-level statements use the three standard Lean axioms. The proof still involves 454 finite certificates. To reproduce it, restore the pinned input archive, run both commands above in `OpenProblems/PenalizedMigration` and use a clean build for an independent check.
