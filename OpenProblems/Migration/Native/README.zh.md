# 闭曲线的自由迁移

**另有一份只用标准公理的完整证明。** 见[新的 Lean 入口与复算说明](../KernelReplay/README.zh.md)。下文记录原先采用原生判定的版本。

**同一初值附近的整体迁移。** 现在还证明了参考曲线的一个 $C^4$ 邻域内，全部光滑周期映射在自由流下都会整体迁移，保留初始参数，无需缩放。[自由流邻域定理](FreeOpenVerified.lean) · [证明及复算](../../PenalizedMigration/Research/OpenMigration/README.zh.md)

[初值定义和唯一闭合参数](../Migration/SeedFinal.lean) · [从单段到全路径的证明](../Research/UnforcedFlow/Continuation/Assembly.zh.md) · [整条自由流](MigrationVerified.lean) · [纯法向表示](FreeNormalVerified.lean) · [独立的正惩罚结论](../../PenalizedMigration/Native/PenalizedVerified.lean)

## 结论

取等弧长参数 $x\in\mathbb R/(2\pi\mathbb Z)$。给定的 27 项角函数经唯一的实参数修正后，产生一条光滑闭浸入，参数速度恒为 8。它的自由弹性流有两个时刻满足

$$
\inf_x Y(0,x) \ge 1/100,\qquad
\sup_x Y(T,x)<-1/1000,\qquad T>0.
$$

这里 $Y$ 是平面位置的第二坐标。证明逐点给出第二个严格不等式，连续性和周期性保证取到最大值。允许自交。这个初值同早期投影闭合的数值文稿有区别。下面的复核只使用本次的整数检验和精确初值。

* `migration` 给出全时自由流和两个高度界，允许切向速度调整参数。
* `free_normal_migration` 给出同一初值的物理时间解，切向速度恒为零。它在含初始时刻的闭区间上联合光滑，越线发生在内部时刻。它复用相邻项目中取惩罚系数为零的材料坐标定理。
* `penalized_migration` 对每个正惩罚系数给出同一初始形状的一种正缩放。`common_window` 给出统一的开区间。这两个定理在[正惩罚项目](../../PenalizedMigration/)内。两个项目共用下列自由轨道的有限数据。

## 验证边界

另有一份[末段独立核验](../Kernel/README.zh.md)。只需约 321 KB 的输入，即可在 Lean 内核里检查物理时间最后一段的两组判定和衔接。完整证明的公理清单保持不变。

[Wire.lean](Wire.lean) 把二进制输入变成 Lean 的自然数常量。表格只提供候选值。[Gates.lean](Gates.lean) 给出 455 组相邻边界。[Arrival.lean](Arrival.lean) 直接通过 `decide +kernel` 检查初末条件。剩余的 454 段中，每段用两个 `native_decide` 判定。第一组模块以 `Part` 开头，检查带符号整数编码的乘积和误差。第二组以 `Check` 开头，使用乘积结论，核实单段解析定理的输入条件。最后使用拼接定理连接相邻边界。

因此具体存在性定理信任 Lean 的原生求值路径和编译器。最终的 `#print axioms` 除了 `propext`、`Classical.choice`、`Quot.sound`，还有恰好 908 个具名的原生判定依赖。每段各有一次 `actual` 和一次 `localFlow`。复核程序逐项检查这些名字。它还核对每个源文件和 3180 个输入文件的 SHA-256。[复核清单](verification.json) 里每个模块的 `computations` 含继承的依赖，不能相加。没有使用假定迁移本身成立的公理。

[纯解析的正惩罚传递定理](../../PenalizedMigration/PenalizedMigration/ChargeProof.lean) 可单独验证。它的输入是自由流的拼接链和端点条件，公理审计不涉及原生计算。只编译各 Lake 库不会执行本目录的 454 段检验。

## 复算

使用 Lean 4.33.1 和项目锁定的 Mathlib。数据来自同仓库的[独立数据分支](https://github.com/qumiha151-wq/lemniscate-stability-lean/tree/b71107ff268b22559f03efbcb6beccc03d5a1253/OpenProblems/Migration/Inputs)，其余证明使用当前源码分支。在含全部分片的目录运行 `python recover.py`。生成的 `Migration-Angle-Inputs.zip` 应为 332027336 字节，SHA-256 为

```text
f5a3838cc80a0fb3a9dc64c1c0b637158605fde638cdde34548a62be3702a6b0
```

用 Python 3.11 或更高版本，需要 NumPy 和 gmpy2。本机转换环境使用的是 `numpy==2.3.5` 和 `gmpy2==2.3.2`。复核脚本会在验证整个压缩包的散列后使用其中的转换代码。把命令中的 ZIP 路径换成实际位置。

只复核自由流时，从 `OpenProblems/Migration` 执行

```sh
lake build Migration.AssemblyFinal Migration.BandTestFinal Migration.CompactTestFinal Migration.FastRateFinal
lake env python Native/replay.py --zip /path/to/Migration-Angle-Inputs.zip
```

要同时复核两条纯法向流结论，从 `OpenProblems/PenalizedMigration` 执行

```sh
lake build PenalizedMigration.ChargeAudit Migration.AssemblyFinal Migration.BandTestFinal Migration.CompactTestFinal Migration.FastRateFinal
lake env python ../Migration/Native/replay.py --zip /path/to/Migration-Angle-Inputs.zip --free-normal --penalized
```

数据准备和整数检查耗时较长。默认每次重新编译本目录的 Lean 模块。可以只用 `--prepare-only` 生成输入，随后省略 `--zip`。仅在同一份可信源码和工具链上恢复自己中断的复核时使用 `--resume`，该选项会沿用之前生成的本地对象。源码或依赖有改动时应完整重建。查看 `.replay/art/` 中各结论的日志。
## 复核记录

[完整复核记录](PlainReplay.json)覆盖编号 000 至 453 的全部区间。先前的复核在 Lean 中逐个指定导入对象。这次单独运行公开脚本，从压缩包重新转换全部 454 组数据，校验 3180 个二进制文件，再用普通导入检查 228 个模块。一次中断后，脚本对本次已经生成的 66 个模块重新核对源码、依赖、对象散列和日志，用 `--resume` 从中断处完成。项目的解析库及同版本 Mathlib 使用预先编译的依赖。

最后用同一批新生成的对象运行 [check_open.py](../../PenalizedMigration/Research/OpenMigration/check_open.py)，复核了自由流和正惩罚流的邻域定理。五个最终结论共用同一组 908 次原生判定。记录中的散列便于核对本次使用的输入、源码和日志，其他机器的日志排版可能不同。
