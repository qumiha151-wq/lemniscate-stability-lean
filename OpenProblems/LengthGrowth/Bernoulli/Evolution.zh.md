# 从几何流到双扭线轨道的收缩

[低能量主定理](BernoulliFlow/BendingLimit.lean) · [主估计](BernoulliFlow/ContractionLaw.lean) · [各阶导数](BernoulliFlow/JetDecay.lean) · [初始能量条件](Entry.zh.md) · [静态耗散](Contraction.zh.md) · [核验记录](evolution-verification.json)

## 结论

设 $X$ 是全局存在的正则闭浸入平面曲线，按自由弹性流的法向速度演化，总转角为零。在任意时刻 $s\ge0$ 开始观察。用 $L$ 表示长度，$\lambda=L/(2\pi)$。以 $x$ 为弧长除以 $\lambda$，令 $k$ 为有向曲率乘以 $\lambda$，$K$ 为一次伯努利双扭线的归一化曲率。

记 $\langle\cdot\rangle$ 为周期平均。令

$$
D(t)=\min_a\langle (k(t,x)-K(x-a))^2\rangle,\qquad
\tau(t)=\int_0^t\lambda(u)^{-4}\,du .
$$

假设 $D(s)\le0.325^2$。特别地，若 $L(s)\int\kappa^2\,d\ell\le4\pi^2+74$，则 [Lean 已证明](BernoulliFlow/UpperContact.lean) $D(s)<0.299^2$。

* [闭球不变和收缩](BernoulliFlow/ContractionLaw.lean)对所有 $t\ge s$ 给出 $D(t)\le D(s)\exp(-0.058(\tau(t)-\tau(s)))$。
* [最后一次长度翻倍的估计](BernoulliFlow/LengthEnvelope.lean)给出 $L(t)^4\le16 L(s)^4+100(2\pi)^4t$。由此 [$\tau(t)\to\infty$，$D(t)\to0$](BernoulliFlow/TimeLimit.lean)。
* 对每个 $m\ge0$，存在 $b_m,C_m>0$，使得在充分晚的时间，对选出的最佳相位 $a(t)$ 有

$$
\sup_{x\in\mathbb R}|\partial_x^m(k(t,x)-K(x-a(t)))|
\le C_m\exp(-b_m\tau(t)).
$$

[形式化陈述](BernoulliFlow/JetDecay.lean)使用每时刻选定的一个最佳相位，证明中只用到它取得最小值。这是曲率到平移轨道的收敛。接下来可[确定固定方向和位置，得到整条曲线的光滑收敛](Orientation.zh.md)。

[能量极限](BernoulliFlow/BendingLimit.lean)和[长度首项系数](BernoulliFlow/LengthLimit.lean)都是确定的。若 $L_B$ 为单位径向尺度下伯努利双扭线的长度，则

$
\lim_{t\to\infty} L(t)\int\kappa^2\,d\ell=36\pi,\qquad
\lim_{t\to\infty}\frac{L(t)}{t^{1/4}}=30^{1/4}L_B .
$

事实上，由曲率及二阶导数的收敛，$\langle kF\rangle$ 趋于 $\frac{15}2(L_B/(2\pi))^4$。对 $\lambda^4$ 求导后恰好得到 $4\langle kF\rangle$，取平均即得长度系数。

## 为什么能从法向运动得到收缩

固定材料起点，弧长坐标随时间移动。[反函数的时间导数](BernoulliFlow/InverseRate.lean)由一维中值定理推出。取 $F=k''+k^3/2$，令 $G$ 表示归一化弧长标签的漂移。由[部分弧长的变化公式](BernoulliFlow/Stretch.lean)和[链式法则](BernoulliFlow/FieldTransport.lean)得到

$$
G(0)=0,\qquad G'=kF-\langle kF\rangle,\qquad
\partial_t k=\lambda^{-4}(-F''-(Gk)').
$$

Lean 中的 [漂移](BernoulliFlow/SpatialDrift.lean) 与 [曲率演化](BernoulliFlow/CurvatureRate.lean) 均从原始浸入推出。上式中的 $G(0)$ 指弧长坐标 $x=0$ 处的值。

在固定时间选最佳平移 $a$，对相邻时刻始终用这个平移计算平方距离 $f_a$。于是 $f_a\ge D$，且当前时刻取等号。写 $h=k-K(\cdot-a)$，令 $w'=kh'$，$\langle w\rangle=0$。由[周期分部积分](BernoulliFlow/LossPairing.lean)

$$
-\tfrac12\lambda^4 f_a'(t)
=\langle(h''+kw)F\rangle\ge 0.029D(t).
$$

只需对这些接触函数求导。若加权距离 $D\exp(0.058\tau)$ 在一段时间上严格增加，减去足够小的正斜率直线后，最小值在右端点之前取得。对应的接触函数此时有负导数，与右侧最小性矛盾。[比较引理](BernoulliFlow/Touch.lean)和[闭球不变性](BernoulliFlow/Sublevel.lean)只需连续性和正时间的导数，无需最佳平移的唯一性或可微性。

最后，收缩给出[归一化弯曲能量的一致界](BernoulliFlow/TubeBending.lean)，进而可用[实际曲线的高阶估计](../LengthGrowth/Smoothing/JetFamily.lean)。对 $h$ 的各阶导数反复使用周期分部积分和一维插值，得到全实线上的[指数估计](BernoulliFlow/JetDecay.lean)。

## 核验

在本目录使用 Lean 4.33.1 运行 `lake build BernoulliFlow`。这部分包含 29 个证明模块、[公理检查](BernoulliFlow/EvolutionAudit.lean)和项目入口，全部无警告。扩大静态半径时重编译了受影响的依赖链。静态耗散与时间演化的合并依赖图含 478 个模块。演化部分检查 302 个声明，其中 255 个定理。公理限于 `propext`、`Classical.choice` 和 `Quot.sound`。
