# 从四种标记到原始闭曲线

给定正整数 $N$，在[四个标记](../MirrorAxes/README.zh.md)中任选一个。对每个充分大、与 $N$ 互素的整数 $M$，[`four_closures`](../../SolitonClassification/Mirror/FourClosures.lean)给出一条具有镜面对称的纯膨胀子。它在最短几何周期上的总转角为 $\sigma N(2\pi)$，有 $2M$ 个简单拐点，最大应力可以超过任意预先指定的界。

[`Marked`](../../SolitonClassification/Mirror/SignedProfile.lean)给出精确结论，拐点数按参数计，在任意起点的左闭右开周期上成立。[镜面对称](../../SolitonClassification/Mirror/MirrorIdentity.lean)在整条实参数线上成立，写成 $X(-s)=-\overline{X(s)}$。

## 周期怎样选

| $M$ | 每段振荡次数 $j$ | 每段转角 | 闭合所用段数 |
| --- | ---: | ---: | ---: |
| 奇数 | $M$ | $\sigma\,2N\pi$ | 1 |
| 偶数 | $M/2$ | $\sigma N\pi$ | 2 |

这里的每段都是支撑周期。[奇偶性](../../SolitonClassification/Mirror/MarkParity.lean)保证 $n$ 和 $j$ 互素，其中 $n$ 是每段转角绝对值除以 $\pi$。最短几何周期与最短支撑周期的判定是两个问题。本组证明表中最后一列给出最短几何周期。

## 为什么没有多重覆盖

曲率及其导数恢复归一化振荡子的两个坐标 $m,v$，从而[恢复相位角](../../SolitonClassification/Mirror/PhaseReading.lean)。例如 $\cos\theta=v/(1+m^2)$。每个几何周期同时给出[正整数个振荡周期](../../SolitonClassification/Mirror/ReadPeriod.lean)和整数圈切向转角。若另一个周期 $b$ 的这两个整数是 $r,z$，表中的闭合长度是 $L$，[比较两种相位增量](../../SolitonClassification/Mirror/CommonLifts.lean)便得到

$$ r L=M b,\qquad r\sigma N=M z. $$

互素性给出 $M\mid r$，所以 $b$ 是 $L$ 的正整数倍。[这一论证](../../SolitonClassification/Mirror/SignedWind.lean)不需要预先知道最短支撑周期。四种标记合并后有几个不同的几何形状还需要另行证明。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Mirror.SignedClosuresAudit`。本组 13 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1269 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Mirror/SignedClosuresAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Selected.Family.Mirror` 中 228 个声明，其中 159 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
