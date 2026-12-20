# 正曲率镜面标记的两种极限

考虑峰值应力趋向无穷、最小相对应力有统一正下界的非短周期闭曲线序列。固定绝对绕数 $N$ 和转角符号 $\sigma$，拐点数写成 $2M$。每条曲线上任取一个正曲率镜面点。

[`LongSeries.localizes`](../../SolitonClassification/Mirror/ParameterLimits.lean) 给出一条子列。沿这条子列，$M$ 趋向无穷，标记的相对应力与两个射击参数同时趋向下表中的一行。$a_*$ 为选定的椭圆轴比，$Q(t)$ 表示 `quarterMass t`，支撑比已乘上 $\sigma$。

| 标记位置 | 相对应力 | 带符号支撑比 | 射击时间 |
| --- | --- | --- | --- |
| 高应力端 | $1$ | $a_*$ | $2N Q(a_*)$ |
| 低应力端 | $a_*^2$ | $1/a_*$ | $2N Q(1/a_*)$ |

[移动标记的收敛](../../SolitonClassification/Mirror/CompactMarks.lean)只要求取模后的弧长落在一个完整周期内。[椭圆主轴判据](../../SolitonClassification/Mirror/OvalMarks.lean)利用横坐标为零排除其余位置。[转角与相位质量](../../SolitonClassification/Mirror/LapLimits.lean)固定了方向和时间。这里的结论是联合子列收敛，允许取点方式在两个端点之间交替。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Mirror.ParameterLimitsAudit`。本组 9 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1353 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Mirror/ParameterLimitsAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Selected.Family.Mirror` 中 780 个声明，其中 596 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
