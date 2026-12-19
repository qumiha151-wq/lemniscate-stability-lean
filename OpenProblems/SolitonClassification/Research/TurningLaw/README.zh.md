# 高应力下的转数、嵌入性与椭圆公式

[转角下界](../../SolitonClassification/Limits/TurnRate.lean) · [实际转数](../../SolitonClassification/Limits/WindingLimit.lean) · [嵌入性](../../SolitonClassification/Limits/SmallTurning.lean) · [一致公式](../../SolitonClassification/Limits/UniformTurnLaw.lean) · [核验记录](verification.json)

记最大应力为 $A^2$，应力与最大应力之比为 $w$，在整个周期上的最小值为 $m$。切向量的有向总转角为 $\alpha=\int k\,ds$，有向转数为 $\alpha/(2\pi)$。沿用[极限方程](../Limits/README.zh.md)的归一化。以下结论适用于满足相应条件的闭合轮廓，不预设存在某个高应力解族。

## 转数控制长度和自交

给定 $\delta>0$，当 $m\ge\delta$ 且 $A^2$ 充分大时，有只依赖于 $\delta$ 的常数 $c>0$，使

$$
|\alpha|\ge cL/A.
$$

这里 $L$ 是实际弧长。这一估计对支撑函数的任意正周期也成立，转角和长度都沿该周期计算。无需预先限制周期长度。于是

- [转数为零](../../SolitonClassification/Limits/MinimumStressLimit.lean)的序列如果最大应力趋于无穷，必有 $m\to 0$。
- 转数有界且 $m\ge\delta$ 时，$L/A$ 有界。在收敛的椭圆子列上，[实际有向转数最终精确等于极限的有向圈数](../../SolitonClassification/Limits/WindingLimit.lean)。
- 转数为 $1$ 或 $-1$ 且 $m\ge\delta$ 时，最大应力充分大就能保证原曲线在任意半开完整周期上单射。这里用到了[短弧估计](../Loops/README.zh.md)。

### 为什么转角不会抵消

应力在切向方向的分量是 $k^2/2\ge 0$。因此可以把它相对切向的夹角连续地取在 $[-\pi/2,\pi/2]$，沿支撑周期走一遍，应力方向的连续辐角与切向的辐角有相同的增量。

在慢弧长坐标中，给定任意窗口宽度 $h$，总有一个起点使这个窗口内的应力转角恰等于平均速率乘以 $h$。证明只需减去线性项，再对周期函数的平移差使用[介值定理](../../SolitonClassification/Limits/MeanIncrement.lean)。

若平均速率能趋于零，就取 $h=\sqrt{\delta}/\omega$，把窗口起点移到原点，再取极限。这样在两个端点会有相同的应力方向。但[极限方程](../../SolitonClassification/Limits/NoParallel.lean)在变时钟 $\theta'=\omega/\sqrt w$ 下给出 $C=C_0\cos\theta-Y_0\sin\theta$，其中 $C$ 的方向就是应力方向。窗口内的时钟增量属于 $(0,1]$，端点同向将迫使 $Y_0$ 与 $C_0$ 共线，进而使 $C$ 在半周内取零，与正应力下界矛盾。

## 从两个实测量得到五个一致渐近式

令 $q=|\alpha|/(2\pi)$，$t=\sqrt m$，并记

$$
I_j(t)=\int_0^{2\pi}(\cos^2 x+t^2\sin^2 x)^{j/2}\,dx,\qquad
P=2q(1+m)\sqrt{3\pi/8}.
$$

给定转数上界和 $m\ge\delta>0$，当 $A^2\to\infty$ 时，下表各行左右两项的差同时一致趋于零。无需先选定收敛子列或指定极限轴比。

| 原曲线上的量 | 由 $q,m$ 算出的主项 |
| --- | --- |
| 长度 $L/A$ | $q I_1(t)/\omega$ |
| 弯曲能 $E/A^3$，$E=\int k^2/2\,ds$ | $\gamma q I_3(t)/\omega$ |
| 变号拐点数除以 $A^2$ | $P$ |
| 不计重数的全部曲率零点数除以 $A^2$ | $P$ |
| 总绝对曲率 $\int\lvert k\rvert\,ds/A^2$ | $\pi P$ |

[量的定义](../../SolitonClassification/Limits/MeasuredEllipse.lean)与[一致估计](../../SolitonClassification/Limits/UniformTurnLaw.lean)分开给出。公式本身没有确定哪些轴比能由实际解实现。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Limits.TurnAudit`。本组 18 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 365 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Limits/TurnAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits` 中 1258 个声明，其中 989 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
