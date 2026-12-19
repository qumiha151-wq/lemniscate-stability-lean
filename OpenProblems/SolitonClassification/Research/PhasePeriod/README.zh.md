# 完整支撑周期内的精确拐点数

[主定理](../../SolitonClassification/Limits/ExactPeriods.lean) · [任意起点](../../SolitonClassification/Limits/SupportCycles.lean) · [修正恒等式](../../SolitonClassification/Limits/PhaseRemainder.lean) · [误差界](../../SolitonClassification/Limits/PeriodAccuracy.lean) · [核验记录](verification.json)

沿用[任意弧段估计](../ArcEstimates/README.zh.md)的记号。最大应力为 $H=A^2$，应力比例为 $w$，慢弧长为 $\tau=(s-o)/A$，$P$ 表示 [Lean 四次振子的周期](../../SolitonClassification/Limits/Oval.lean) `cycle`。

给定 $\delta>0$，若全程 $w\ge\delta$ 且 $H$ 足够大，每个曲率零点都是简单零点。对实际长度为 $Au$ 的任意支撑周期，有一个正整数 $j$，使任意起点的半开周期内恰有 $N=2j$ 个拐点。并且对每个慢弧长起点 $x$ 都有

$$
\left|\frac{N}{H}-\frac{\sqrt2}{P}
 \int_x^{x+u}\sqrt{w(\tau)}\,d\tau\right|
\le \frac{C_\delta\,u}{P H^2}.
$$

常数 $C_\delta$ 的[显式表达式](../../SolitonClassification/Limits/PhaseTail.lean)只涉及 $\delta$ 和已证明的全局常数。无需给周期长度或转角设上界。若区间没有覆盖完整的支撑周期，仍可用[一般弧段估计](../ArcEstimates/README.zh.md)。

## 为什么正好有两倍的零点

取 $K=k/A$、$J=k_s/H$、$r=\sqrt{2w}$、$m=K/r$、$v=J/w$。关系 $m^4+v^2=1$ 把 $(m,v)$ 放到一个固定振子上。[全局相位](../../SolitonClassification/Limits/GlobalPhase.lean) $\phi$ 满足 $m=M(\phi)$，$v=V(\phi)$，其速度在给定应力下界和足够大峰值时[严格为正](../../SolitonClassification/Limits/HighPhase.lean)。

支撑周期保持相位速度不变，所以不论起点，相位的增量都相同。从 $V=1$ 的点出发，[下次回到相同状态](../../SolitonClassification/Limits/FullPhase.lean)要求相位增加 $jP$。曲率零点恰好落在相位格点 $(P/2)\mathbb Z$。半开区间因此[精确包含](../../SolitonClassification/Limits/CountFullCycles.lean) $2j$ 个零点，起点自身是零点时也成立。

## 抵消快速振荡

用 $F=(k_{ss}+k^3/2)/A$ 和切向分量 $G$ 表示归一化的力，$a$ 是膨胀参数。对慢弧长求导有

$$
2\phi'=Hr-mF/w,\qquad G'=a-HKF,\qquad w'=vF.
$$

由此直接得到

$$
\frac{d}{d\tau}\left[
H\left(2\phi-H\int_0^\tau r\right)-\frac{G}{rw}\right]
=\frac{3GvF}{r^3 w}-\frac{a}{rw}.
$$

右端的绝对值至多为 $C_\delta$。沿一个支撑周期积分，修正项 $G/(rw)$ 在两端相消，再用 $2\Delta\phi=NP$ 就得到上面的估计。这个推导保留了原曲线的应力函数，全程无需先取极限。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Limits.PhasePeriodAudit`。本组 16 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 378 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Limits/PhasePeriodAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits` 中 1358 个声明，其中 1071 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
