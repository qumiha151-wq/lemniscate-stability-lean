# 高应力双拐点解的完整有向分类

[存在与唯一](../../SolitonClassification/Limits/UniqueRational.lean) · [全部解与覆盖次数](../../SolitonClassification/Limits/AllShortCurves.lean) · [转角判据](../../SolitonClassification/Limits/AngleRigidity.lean) · [核验记录](verification.json)

设一条闭合浸入曲线存在一个支撑周期，恰有两个变号拐点。记这一段上的曲率积分为 $\alpha$，它是带符号的实数。峰值应力充分大后，**$\alpha$ 唯一决定这条有向曲线的形状和峰值应力**。这里允许绕相似中心旋转和改变弧长起点，遍历次数另计。结论限于上述双拐点情形。

## 哪些角度会出现

- 任意给定 $B$，存在 $R\ge B$ 和 $\delta>0$，使每个 $0<|\alpha|<\delta$ 且 $\alpha/(2\pi)$ 为有理数的角度都有峰值应力大于 $R$ 的原始闭合解。在峰值应力至少为 $R$ 的双拐点类中，同角度的解都与之相同，允许上述旋转、平移起点和多次遍历。
- 反过来，[这一类解的转角](../../SolitonClassification/Limits/ConverseAngle.lean)必为 $2\pi$ 的非零有理倍数。峰值应力趋于无穷时，绝对转角趋于零。

将 $\alpha/(2\pi)=m/j$ 写成最简分数，$j>0$。用 $\ell$ 记最短支撑周期的弧长。

| 遍历方式 | 长度 | 曲率积分 | 简单拐点数 |
| --- | --- | --- | --- |
| 一个支撑周期 | $\ell$ | $\alpha$ | $2$ |
| 第一次闭合 | $j\ell$ | $2\pi m$ | $2j$ |
| 闭合后共遍历 $d$ 次 | $dj\ell$ | $2\pi dm$ | $2dj$ |

[覆盖次数](../../SolitonClassification/Limits/CoverRotation.lean)由位置函数的最短周期决定。计数在任意半开周期区间内成立。若 $m=\pm1$ 且 $j$ 充分大，原始闭合解[没有自交](../RealCycle/README.zh.md)。

已知拐点数与转数，还可用[有界误差公式](../ShortLaw/README.zh.md)估计实际最大应力。

## 为什么两个解析分支已经穷尽这一类解

1. 把原曲线的正峰处应力选为新的截面尺度。[缩放后的解析解](../../SolitonClassification/Limits/ScaleTrajectory.lean)与原曲线有相同的快频率、伸缩系数和同一相位的应力。
2. 两条轨道一致靠近同一圆形极限。由[单周期唯一性](../SingleCycle/README.zh.md)得到精确相等。[两个符号分支](../../SolitonClassification/Limits/CoverBoth.lean)分别覆盖对应方向的全部高应力双拐点解。
3. 匹配[弧长和曲率](../../SolitonClassification/Limits/MatchedCurvature.lean)后，[实际转角](../../SolitonClassification/Limits/MatchedTurn.lean)等于解析解的返回角。它的符号决定分支，大小通过[局部反函数](../CycleGraph/README.zh.md)确定唯一参数。
4. 同一角度给出同一峰值应力，再应用原曲线的刚性定理。曲线闭合要求转角是 $2\pi$ 的有理倍数，[约分](../../SolitonClassification/Limits/ReducedAngle.lean)即可分离最短遍历和覆盖次数。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Limits.AngleClassAudit`。本组 28 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 547 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Limits/AngleClassAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits` 中 2418 个声明，其中 1879 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
