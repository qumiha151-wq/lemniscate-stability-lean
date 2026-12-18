# 正长度惩罚下的整体迁移

可以先选定闭曲线的形状，再给出任意正的惩罚系数，最后只改变曲线的大小。这样得到的曲线有一个光滑的纯法向弹性流解，会整体越过固定直线。若惩罚系数有界，还能为整个形状邻域选同一个缩放阈值。

独立入口 [Penalized.lean](Penalized.lean) 给出下列三个结论，命名空间为 `Verification.Penalized`。

| 定理 | 精确的量词或条件 |
| --- | --- |
| `penalized_migration` | 存在一个形状，对任意 $\lambda>0$，有某个正缩放 $c$ 使其迁移 |
| `common_window` | 对某个 $\varepsilon>0$，所有 $c>0$ 与 $|\lambda(8c)^2|<\varepsilon$ 的组合都成立 |
| `penalized_open` | 先固定 $C^4$ 邻域，再给任意 $B\ge0$，可取 $s>0$ 使邻域内全部曲线在 $0<c<s$ 且 $|\lambda|\le B$ 时都能迁移 |

证明复用[自由流的参考轨道](../../Migration/KernelReplay/Chain.lean)及[端点核验](../../Migration/KernelReplay/Ends.lean)。惩罚传递和邻域论证见[参数传递](../Research/ParameterTransfer.zh.md)与[邻域证明](../Research/OpenMigration/README.zh.md)。参考轨道仍需 454 段计算。此入口与自由问题的最终结论分别检查，均只依赖 `propext`、`Classical.choice` 和 `Quot.sound`。

按[复算说明](../../Migration/KernelReplay/README.zh.md)恢复同一份压缩包，在 `OpenProblems/PenalizedMigration` 中执行

```sh
lake build PenalizedMigration.BasinAnswer Migration.Rolling.Boundaries Migration.Rolling.Producer Migration.Rolling.Large
lake env python ../Migration/KernelReplay/verify.py --zip /path/to/Migration-Angle-Inputs.zip --problem penalized
```

不要把只编译库或 `--one` 运行当作完整复核。省略 `--problem penalized` 可以共用一次复算同时检查两类结论。详情见[最终公理与摘要记录](../../Migration/KernelReplay/verification.json)。

## English summary

A single shape works for every positive length penalty after scaling. For any bounded penalty range there is one scale threshold for an entire neighbourhood of smooth curves. The shape neighbourhood is chosen first. The three statements in [Penalized.lean](Penalized.lean) have their own verification entry point and use the common free-flow certificate.
