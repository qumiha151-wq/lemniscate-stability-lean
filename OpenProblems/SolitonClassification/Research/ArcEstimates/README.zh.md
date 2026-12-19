# 任意弧段上的拐点数、总绝对曲率与弯曲能

[主定理](../../SolitonClassification/Limits/ArcEstimates.lean) · [物理量定义](../../SolitonClassification/Limits/ArcQuantities.lean) · [符号约定](../../SolitonClassification/Limits/SignChanges.lean) · [核验记录](verification.json)

对[闭合自相似曲线](../../SolitonClassification/Limits/HighProfile.lean)，在应力最大点 $o$ 取慢变量 $\tau=(s-o)/A$。其中 $s$ 是弧长，$A^2=\max |S|$，$S=\tfrac12 k^2T+k_sN$。记

$$
w=|S|/A^2,\qquad \epsilon=A^{-2},\qquad \alpha=\epsilon^{1/3},\qquad
Q_I=\frac{\sqrt 2}{\mathrm{cycle}}\int_I\sqrt w\,d\tau .
$$

这里 $\mathrm{cycle}$ 是[四次振子](../../SolitonClassification/Limits/Oval.lean)的周期，与研究稿中的 $P$ 满足 $P=\sqrt2\,\mathrm{cycle}$。对慢变量的半开区间 $I=[u,v)$，在物理弧段 $[o+Au,o+Av)$ 上数曲率变号零点 $N_I$，并计算 $V_I=\int |k|\,ds$ 和 $E_I=\tfrac12\int k^2\,ds$。

`arc_estimates` 给出一个统一的 $C>0$。对每条满足 $A^2\ge1$ 的曲线、每个 $u\le v$，同时有

$$
\begin{aligned}
|\epsilon N_I-Q_I|&\le C(\epsilon+\alpha |I|),\\
|\epsilon V_I-\pi Q_I|&\le C(\epsilon+\alpha |I|),\\
|E_I/A^3-\gamma\int_I w\,d\tau|&\le C(\epsilon+\alpha^2 |I|).
\end{aligned}
$$

第一行对所有不同零点的总数也成立。`ArcLaw.count` 允许在这两种计数之间任意选取一部分非变号零点，并证明计数有限。区间可以跨越任意多个周期，也可以穿过应力和位置同时为零的点。

## 证明要点

1. [高应力段](../../SolitonClassification/Limits/WeightedClock.lean)上有严格递增的相位。振子的[所有零点相隔半周期](../../SolitonClassification/Limits/HalfWave.lean)，用[整数计数](../../SolitonClassification/Limits/LatticeCount.lean)可将单段误差限制在一个零点以内。用 $\arctan(\cos x)$ 算出[一周期的绝对值积分](../../SolitonClassification/Limits/AbsoluteMoment.lean)恰为 $\pi$。
2. [低应力段](../../SolitonClassification/Limits/ThirdOscillation.lean)上令 $U$ 为归一化载荷的统一上界。若 $w\le2U\alpha^2$ 且慢长度至多 $\alpha^2/(14U+1)$，则至多有三个不同零点。四个零点会给出[三次罗尔定理](../../SolitonClassification/Limits/FourZeros.lean)所需的消失点。[短区间唯一性](../../SolitonClassification/Limits/ShortUniqueness.lean)只估计三阶导数之差，旋转产生的常数项自动消去。
3. [拼接引理](../../SolitonClassification/Limits/JoinEstimates.lean)从左向右取首次进入低应力区的点，把切换误差计入随后的短区间。只有最后一段可能不足规定长度。对[弯曲能](../../SolitonClassification/Limits/BendingRate.lean)，周期原函数带有 $\sqrt{2w}$ 权重，切换点处可以多得一个 $\alpha$ 因子。[拐点数](../../SolitonClassification/Limits/CountRate.lean)与[总绝对曲率](../../SolitonClassification/Limits/AbsoluteRate.lean)使用同一套拼接方法。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Limits.ArcEstimatesAudit`。本组 22 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 268 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Limits/ArcEstimatesAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits` 中 717 个声明，其中 547 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
