# 支撑周期的转角和五项一致估计

[主定理](../../SolitonClassification/Limits/SupportLaw.lean) · [误差定义](../../SolitonClassification/Limits/SupportPrediction.lean) · [有向转角](../../SolitonClassification/Limits/SupportHeading.lean) · [核验记录](verification.json)

一条闭合轮廓的曲率、曲率导数和位置在切向、法向上的两个分量，可能在整条曲线闭合前就同时重复。这样的[支撑周期](../../SolitonClassification/Limits/SupportRotation.lean)可以带有旋转。以下结论允许周期的两个端点在平面中不同，也允许选取最小周期的任意正整数倍。

## 可直接用于原曲线的结论

设最大应力为 $A^2$，最小应力与最大应力之比为 $m$。沿一个支撑周期测量实际弧长 $\ell$、总转角 $\alpha$ 和弯曲能 $E=\int k^2/2\,ds$，令

$$
u=\ell/A,\qquad q=\frac{|\alpha|}{2\pi},\qquad
I_j(t)=\int_0^{2\pi}(\cos^2 x+t^2\sin^2 x)^{j/2}\,dx,\qquad
P=2q(1+m)\sqrt{3\pi/8}.
$$

这里 $q$ 可以是非整数。给定 $\delta,\varepsilon>0$ 及上界 $B$，只要 $m\ge\delta$ 且 $u\le B$ 或 $|\alpha|\le B$ 两个上界中至少满足一个，最大应力充分大时，下表各行左右之差的绝对值都小于 $\varepsilon$。

| 一个支撑周期内的量 | 主项 |
| --- | --- |
| $u$ | $q I_1(\sqrt m)/\omega$ |
| $E/A^3$ | $\gamma q I_3(\sqrt m)/\omega$ |
| 变号拐点数除以 $A^2$ | $P$ |
| 所有不同曲率零点的个数除以 $A^2$ | $P$ |
| 总绝对曲率除以 $A^2$ | $\pi P$ |

计数沿以应力峰值起始的半开周期进行。同时，至少有一项成立

- $m>1-\varepsilon$。
- 存在正整数 $k$ 使 $\big||\alpha|-k\pi\big|<\varepsilon$。

因而只要 $m$ 和 $1-m$ 都有统一正下界，绝对转角必趋近正整数个半圈。这里没有排除近圆情形的极短周期，也没有断言所有候选轴比都能实现。

## 证明思路

1. [最小值和极限](../../SolitonClassification/Limits/SupportMinimum.lean)。把全局最小应力点移回一个支撑周期，取极限得到 $m\to t^2$，其中 $t$ 是极限椭圆轴比。若 $u\to0$，最小值就和峰值重合，只能有 $t=1$。
2. [半圈条件](../../SolitonClassification/Limits/HalfRevolution.lean)。非圆时，$\cos^2\theta+t^2\sin^2\theta$ 回到 $1$ 迫使 $\sin\theta=0$。圆形时[方向恰好随时钟转动](../../SolitonClassification/Limits/CircularFrame.lean)，任何角度的积分都与角度成正比。
3. [实数转角](../../SolitonClassification/Limits/SupportHeading.lean)。把实际应力方向和定向参考方向的辐角差限制在 $[-\pi,\pi]$ 中。再用端点旋转因子的收敛，消去可能相差的整圈数。
4. [积分换元](../../SolitonClassification/Limits/PartialPower.lean)与[计数极限](../../SolitonClassification/Limits/SupportMoments.lean)。把圆弧和整数个半圈的积分统一写成完整椭圆积分乘以 $q$。若只给转角上界，[转角下界](../TurningLaw/README.zh.md)会自动给出 $u$ 的上界。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Limits.SupportAudit`。本组 12 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 376 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Limits/SupportAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits` 中 1319 个声明，其中 1036 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
