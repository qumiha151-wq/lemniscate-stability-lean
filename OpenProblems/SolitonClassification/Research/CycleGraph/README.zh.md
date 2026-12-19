# 用一个平均方程构造两个实解析分支

[两个符号分支](../../SolitonClassification/Limits/AnalyticCycle.lean) · [取转角为参数](../../SolitonClassification/Limits/InvertAngle.lean) · [逐点微分方程](../../SolitonClassification/Limits/SolvedRates.lean) · [核验记录](verification.json)

对每一个 $q=\pm\sqrt{3\gamma}$，在逆快频率 $\varepsilon=0$ 附近有一族实解析的周期解。转角可作为局部参数。任意充分小且满足 $\alpha q<0$ 的转角，都对应本分支上唯一的小正参数 $\varepsilon$。

这一步构造的是一个周期内的解。当累计转角为 $2\pi$ 的整数倍时，[弧长重构和最短闭合周期](../RealCycle/README.zh.md)给出实际的闭曲线。

## 为什么只需要一个平均方程

以四次振子的正峰为相位原点，记 $m=M(t+\mathrm{crest})$，$v=V(t+\mathrm{crest})$，振子周期为 $P$。此处 $\varepsilon$ 是快频率的倒数，在截面应力为 $A^2$ 的尺度下为 $\sqrt2/A^2$。以下周期平均都取在 $[0,P]$。

用 $x,y$ 表示应力标架中的两个位置分量，用 $u$ 表示归一化应力模的平方根的倒数，引入速度修正 $h$。令

$$
F=-xv-ym^2,\qquad D=uh,\qquad B=m^2Fu^2D.
$$

精确方程写成

$$
\begin{aligned}
x'&=\varepsilon(m^2D+yB), & y'&=\varepsilon(-vD-xB),\\
u'&=-\tfrac12\varepsilon vFu^3D, & h&=1+\tfrac12\varepsilon mFu^3h.
\end{aligned}
$$

在零相位固定 $x(0)=0,\ y(0)=y_0,\ u(0)=1$。相似运动的旋转系数始终为零。

1. 对前三个方程分别使用[减去均值的周期原函数](../../SolitonClassification/Limits/CycleInverse.lean)。在连续周期函数空间中，积分方程只涉及乘法、加法和有界线性算子。零参数处对四个函数的导数是恒等映射，所以有[实解析的局部解](../../SolitonClassification/Limits/CycleImplicit.lean)。
2. [反射](../../SolitonClassification/Limits/ReversibleGraph.lean)和局部唯一性使 $x$ 为奇函数，$y,u,h$ 为偶函数。于是 $y'$ 和 $u'$ 所需的平均条件自动成立。
3. 剩下 $m^2D+yB$ 的平均值。零参数处它等于 $\gamma-y_0^2/3$，两个根都是单根。[标量隐函数定理](../../SolitonClassification/Limits/SolveAverage.lean)给出 $y_0=y_0(\varepsilon)$，从而恢复三个微分方程。

## 转角和时长

每圈应力方向的转角和归一化时长分别为

$$
\alpha=\varepsilon P\,\overline B,\qquad
T=\varepsilon P\,\overline D.
$$

[两者在零点的导数](../../SolitonClassification/Limits/BranchClock.lean)分别为 $-Pq/3$ 和 $P$。转角导数非零，因而存在双向的局部实解析反函数。正参数足够小时，$u,h$ 在整个周期上都至少为 $1/2$。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Limits.CycleGraphAudit`。本组 22 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 493 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Limits/CycleGraphAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits` 中 2075 个声明，其中 1607 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
