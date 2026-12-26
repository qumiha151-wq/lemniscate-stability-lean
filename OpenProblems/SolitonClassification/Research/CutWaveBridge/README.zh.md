# 四条匹配关系的刚性

[分类索引](../NearMinimum/README.zh.md) · [径向二择一](../MarkedAlternative/README.zh.md) · [波段差分估计](../PhasePropagation/README.zh.md) · [研究稿第 4 节](../HighStress/NearMinimumClassification.md)

设两条待比较的曲线有相同零点计数，且径向两端的符号相同。在每条曲线上，从两端截面出发，在同一半相位处会合。[`Cubic.rigidity`](../../SolitonClassification/NearMinimum/MatchingRigidity.lean) 证明，只要满足 `Trial` 的单侧估计及 `Meet` 的端点匹配，四个变化量必满足

$$
 U=V=K=0,\qquad L=L'.
$$

这里 $U,V$ 是两个相对截面半径的归一化变化，$K$ 是缩放螺距的变化，$L,L'$ 是两侧径向转角的变化。

## 三个实数与一个方向

记 $r=(1+R_{\rm cut})/R_*$，$P=r^{-4/3}$。两侧各在向外的坐标系中计算。[终点响应](../../SolitonClassification/NearMinimum/TerminalResponse.lean) 给出

| 参与匹配的量 | 同一曲线上的两端 | 两条曲线相减后 |
| --- | --- | --- |
| $rm$ | 相等 | 跟随本侧半径变化的符号 |
| $rW$ | 互为相反数 | 跟随本侧半径变化的符号 |
| $P^{-1}tAY$ | 互为相反数 | 半径变化为零后跟随共同的 $K$ |

前两行合起来排除任何非零的 $U,V$，第三行随即排除非零的 $K$。最后用复方向相等及正弦函数在零处的严格导数得到 $L=L'$。无需预先固定两条曲线的转角相差多少整圈。

## 与实际截面的衔接

[`CutWaveBridge`](../../SolitonClassification/NearMinimum/CutWaveBridge.lean) 构造由截面喷射数据启动的带驱动方程，给出零点计数对应的精确半相位和参数变换。振荡原函数的基点取在公共终点，故 `Launch.view_end` 直接给出切向转角。`input_variation` 证明内层两个驱动系数及初值的归一化差分都趋于零。

`Cubic.exclude` 将上述结果与径向非平凡差分的矛盾连在一起。它需要实际相位反函数、单条轨道的 `Whole`、终点匹配和固定相位的 `Entry`。本页的结论以这些几何与起始条件为前提。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.NearMinimum.CutWaveBridgeAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1639 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/NearMinimum/CutWaveBridgeAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.NearMinimum` 中 2306 个声明，其中 1565 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
