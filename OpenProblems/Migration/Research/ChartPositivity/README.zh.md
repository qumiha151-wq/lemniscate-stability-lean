# 两个加权界如何保证正质量和曲线简单

[`admissible_of_bounds`](../../Migration/Carrier/Correction/ChartPositivity.lean) 对固定 $\kappa>0$、$C\ge0$ 和自然数 $p$ 成立。设 $A=C(1+\log n)^p$。对充分大的 $n$，若修正满足[带权方程](../ExactChart/README.zh.md)，高度修正周期为 $2\pi$，且在 $t\le0$ 上
$$
 |Y'|\le Ar_*,\qquad (|\sin q|+d(t))|B|\le Ar_*,
$$
那么合成场满足式（2.1），并有以下结论。

| 量 | 下界 |
| --- | --- |
| 水平伸缩率 $1+2a$ 和 $D^2=1+2b$ | 严格大于 $1/2$ |
| 两个转弯处的高度斜率绝对值 | $e/2$ |
| 材料密度 $D(\sin^2 q+z^2)$ | 处处严格为正 |
| 上半圆与对应下半圆之间的高度差 | $e\sin q$ |

[`Weighted.control`](../../Migration/Carrier/Correction/ChartPositivity.lean) 先从实际脉冲估计得到 $|b_p|\le C_0\lambda$，再用 $d(t)\ge e$ 消去修正中最不利的权重，得到
$$
 |b|\le C_0\lambda+A\lambda^{1/4}.
$$
两项都趋于零。高度方面，由[修正半径](../CorrectionRadius/README.zh.md)可知 $Ar_*\le e/\pi$，正好满足[几何稳定性](../PastEmbedding/README.zh.md)所需的条件。这一步只依赖两项加权估计，仍需构造具有相应界的修正解。

## 接续证明

[不在转弯点除以正弦的求导法](../TurnRegularity/README.zh.md)由两侧极限和连续商直接推出转弯处的导数。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Correction.ChartPositivityAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 120 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Correction/ChartPositivityAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Correction` 中 422 个声明，其中 239 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
