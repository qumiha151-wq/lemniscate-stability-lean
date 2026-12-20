# 四种标记的实际应力和曲率

[`all_markings`](../../SolitonClassification/Mirror/MarkedThreshold.lean) 给出统一的量词顺序。先固定 $N\ge1$、峰值应力下界 $B$、下限 $\delta<t_*^2$ 和误差 $\varepsilon>0$。对所有充分大的 $M$ 且 $\gcd(N,M)=1$，四种标记各自都能得到[原始闭曲线](../SignedClosures/README.zh.md)，满足

$$
\max |S|>B,\qquad \min w>\delta,\qquad |\min w-t_*^2|<\varepsilon,\qquad w=\frac{|S|}{\max|S|}.
$$

## 两个标记的位置

设 $L$ 是构造中一段支撑周期的实际弧长。下表给出 $s=0,L/2$ 处的 $w$ 的极限。曲率符号一栏是在恢复正向后，第二个标记相对于第一个标记的变化。

| $M$ | 从高应力端出发 | 从低应力端出发 | 曲率符号 |
| --- | --- | --- | --- |
| 奇数 | $1,1$ | $t_*^2,t_*^2$ | 相反 |
| 偶数 | $1,t_*^2$ | $t_*^2,1$ | 乘以 $(-1)^{M/2}$ |

[`Locations`](../../SolitonClassification/Mirror/PhysicalMarks.lean) 明确给出了误差和导数。两点的曲率导数都严格为零。[曲率符号的关系](../../SolitonClassification/Mirror/MarkCurvature.lean)对实际曲线精确成立。表中的应力只取极限值，没有断言有限 $M$ 的标记恰在全局极值点上。

## 为什么两类起点有相同的下限

以起点为单位，[应力在整条参数线上一致逼近](../../SolitonClassification/Mirror/WholeWidth.lean) $\cos^2\xi+a^2\sin^2\xi$，其中 $a=t_*$ 或 $1/t_*$。[最大值和最小值](../../SolitonClassification/Mirror/MeasureExtrema.lean)分别趋于 $\max(1,a^2)$ 和 $\min(1,a^2)$。用[真实峰值归一化](../../SolitonClassification/Mirror/PeakNormalization.lean)后，二者的比值总是趋于 $t_*^2$。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Mirror.MarkedStressAudit`。本组 11 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1279 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Mirror/MarkedStressAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Selected.Family.Mirror` 中 299 个声明，其中 215 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
