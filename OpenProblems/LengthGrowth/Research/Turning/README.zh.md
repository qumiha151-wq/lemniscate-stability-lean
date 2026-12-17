# 转数怎样约束弹性力

[三页中文导读源码](Guide.zh.tex) · [五页英文证明](Turning.tex) · [实际曲线与流](../../LengthGrowth/Turning/Evolution.lean) · [核验记录](verification.json)

一条闭曲线的曲率可以反复变号。给定长度和非零转数，单看弹性力沿一个方向的部分，积分就有精确下界。多重覆盖的圆恰好取等。整个证明只用两个函数的导数和一个最大值论证。

设 $K=\int k\,ds$，$m=K/L\ne0$，$\sigma=\operatorname{sgn}m$，$F_\lambda=k_{ss}+k^3/2-\lambda k$。对所有满足 $2\lambda\le m^2$ 的实参数，证明给出

$$
\int(\sigma F_\lambda)_+\,ds\ge L|m|\left(\frac{m^2}{2}-\lambda\right)
 +\frac{|m|^3}{2}\int\frac{(k-m)^2}{k^2+m^2}\,ds.
$$

最后一项在临界值处仍能区分恒定曲率和变化的曲率。证明先选一个正的参考值，最后才取平均曲率的绝对值。沿弧长记 $v=k_s$。将 $v$ 和一个反正切函数比较，取绝对值较小的那个。两个闭集覆盖整个周期，在交集上两个值相等。即使两种取法切换无穷多次，最大值论证也能把导数不等式积分。

## 流的推论

记 $R=1+L^{-1}\int (k-m)^2/(k^2+m^2)\,ds$。总有 $1\le R\le3$，下端取等当且仅当曲率恒定。在自由弹性流上，令 $E=\frac12\int k^2\,ds$，$D=\int F_0^2\,ds$，$C=K^6R^2/(4L^5)$。

* 力的绝对值积分至少是 $|K|^3R/(2L^2)$，能量耗散 $D\ge C$。从任意时刻 $a\ge0$ 起，$\int_a^\infty C(t)\,dt\le E(a)$。
* 对所有 $\lambda\le0$ 同时使用平方估计，可得 $L'\ge Lm^4R/2-\sqrt{(2E-Lm^2)(D-C)}$。先积分再选参数，还得到比较两个时刻长度的定理。
* 这些结论用于非零转数。第 1.2 节长度问题的反例具有零转数。它的[反例构造](https://github.com/qumiha151-wq/lemniscate-stability-lean/tree/research/remaining-open-problems/OpenProblems/LengthGrowth/Research/Barrier)和[弧长分布](https://github.com/qumiha151-wq/lemniscate-stability-lean/tree/research/remaining-open-problems/OpenProblems/LengthGrowth/Research/Winding)另有独立入口。

## 形式化范围

[闭集比较与角度导数](../../LengthGrowth/Turning/Calibration.lean) · [单侧、凸函数和平方估计](../../LengthGrowth/Turning/Estimate.lean) · [任意参数下的闭浸入与流](../../LengthGrowth/Turning/Evolution.lean) · [公理检查](../../LengthGrowth/Turning/Audit.lean)

本次涉及 105 个模块。Lean 内核重放读入 1,366 项安全声明，未引入项目公理，没有跳过不安全或部分定义。5 个自动生成的等式定理与更早的名称相同，核对陈述后又用新名字重放了证明。公理检查覆盖 1,300 项相关命名空间声明，其中本组 176 项。两种统计范围不同，核验命令见[英文说明](README.md)。
