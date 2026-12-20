# 最短支撑周期上的两个镜面标记

[`Grid.packets` 与 `Packet.support`](../../SolitonClassification/Mirror/MarkedGenerators.lean) 适用于[四种构造](../MarkedStress/README.zh.md)以及每个充分大且与 $N$ 互素的 $M$。设实际闭合长度为 $L_{\rm geo}$，构造中一段的弧长为 $L$。

- $L$ 同时是最小正曲率周期和最小正支撑周期，且 $L_{\rm geo}/L$ 在 $M$ 为奇数时等于 $1$，偶数时等于 $2$。在一个支撑周期内有 $2j>2$ 个拐点，因而[排除了短周期例外](../../SolitonClassification/Mirror/SupportGenerator.lean)。
- 左闭右开区间 $[0,L)$ 内[恰有两个镜面标记](../../SolitonClassification/Mirror/MirrorPointSet.lean)，分别在 $0$ 和 $L/2$。这里标记 $s$ 满足 $X(s-x)=z\,\overline{X(s+x)}$ 对所有实数 $x$ 成立，且 $|z|=1$。计数对象是参数点。同一条镜轴可以经过多个标记。

## 用一个固定区间排除小周期

[任意曲率周期](../../SolitonClassification/Mirror/StressShifts.lean)使振荡相位前进整数 $r$ 圈。因此每个整数倍在应力参数上都回到起点的应力值。极限应力函数以 $2$ 为周期，相应步长为 $2nr/j$。

如果这个步长不是 $2$ 的整数倍，把它移到 $[-1,1)$ 里，记绝对值为 $x>0$。取 $m=\lceil 1/(2x)\rceil$，便有 $mx\in[1/2,3/2]$。[这个区间上](../../SolitonClassification/Mirror/ForbiddenStripe.lean)的极限应力与起点值有正距离，与[整条参数线上的一致逼近](../MarkedStress/README.zh.md)矛盾。于是 $j\mid nr$，再由 $\gcd(n,j)=1$ 得到 $j\mid r$。这就[排除了所有更短的周期](../../SolitonClassification/Mirror/MarkedPrimitive.lean)，无需逐一估计可能的因数。

镜面标记使曲率关于该点偶对称。把两次反射复合为平移，[所有可能的标记](../../SolitonClassification/Mirror/TwoCenters.lean)便落在 $(L/2)\mathbb Z$ 上。反向结论由构造的反射和平移公式给出。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Mirror.SupportMarksAudit`。本组 11 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1289 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Mirror/SupportMarksAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Selected.Family.Mirror` 中 367 个声明，其中 273 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
