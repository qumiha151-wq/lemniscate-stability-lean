# 从首次接触到曲率控制

**结论范围。** [总定理](../../../Migration/ClockworkFinal.lean)把自由弹性流的半平面迁移归结为参考数据的若干条件和一个关于真实解的严格改进估计。目前这是一条条件定理。分段复算只检验各常数之间是否相容。具体存档的全部 Lean 实例和严格改进的解析证明仍未完成。

## 1　同时比较一族真实解

每个逆向时间点都给出一条闭合、等速参数化的参考曲线。从每一点启动真实流，固定一个共同的观察时刻，改变启动点。这样比较的两端恰好是参考曲线和一条实际演化到该时刻的曲线。沿途的导数满足变分方程。逆向编号 $j=0,\ldots,453$，正向编号 $i=453-j$。一段内部用 $a$ 表示启动参数，$T$ 为观察点距终端的物理时间，真实流经过 $t_j(a)-T$。

[周长变分](../../../Migration/ClockworkVariation.lean)把周长的导数写为法向变分与曲率的积分配对。弯曲能量给出系数 400。[任意子区间估计](../../../Migration/ClockworkCompare.lean)只用启动参数开区间内的增长界。逐段相加得到

$$
 |L_{\rm true}-L_{\rm projected}|\le400\sum_{m\le j}d_m
 \le400/200000=1/500<1/400.
$$

即使正在检查的启动点还没有任何增长估计，右端仍然成立。设参考切向为 $e^{if}$，均值为 $g$。闭合投影后平均速率因子为 $\langle|e^{if}-g|\rangle$。与 $e^{if}$ 作内积得下界 $1-|g|^2$，均方根给出上界 1。利用 $|g|\le 1/100$ 和参考半径 $\rho\ge 15/2$，从周长门槛 $1/400$ 推出

$$
 0.9998\le\frac{L_{\rm true}}{2\pi\rho}\le1.0001.
$$

[Plan.safe](../../../Migration/ClockworkInduction.lean)给出只监测周长的版本。[Plan.exclude](../../../Migration/ClockworkExclude.lean)把形状也纳入同一论证，避免先假定全程增长以证明全程增长。

## 2　曲率的两个条件

令 $R=L_{\rm true}/(2\pi)$，$k>0$ 为本段给定的缩放参数，$\sigma=R/k$，$x$ 为周期 $2\pi$ 的等速参数。于是 $D=\sigma\partial_{\ell}=k^{-1}\partial_x$，$\ell$ 为物理弧长。记 $v=\sigma\kappa$，$w=Dv$。参考曲率 $u$ 和 $t=Du$ 可整体平移一个相位。所需的两个界为

$$
 |v-u|\le4\cdot10^{-5}, \qquad |Dw|\le8 .
$$

由 $|Dt|\le5/2$，对 $v-u$ 在缩放弧长中取步长 $1/360$ 的中心差分，得

$$
 |w-t|\le360\cdot4\cdot10^{-5}+(8+5/2)/720<0.03.
$$

因此无须单独证明一阶导数接近。[中心差分](../../../Migration/ClockworkLandau.lean)和[矩阵转移](../../../Migration/ClockworkShape.lean)均已核验。

沿用[原二阶矩阵](Square.zh.md)，以 $a,b,c$ 表示参考辅助场。置 $e=v-u$，$A=v^2-u^2$。保留 $a$，把另两个场改为 $b+7A/4$ 和 $c+et$。直接展开得到

$$
\begin{aligned}
 \Delta G_{11}&=A,\\
 \Delta G_{01}&=et-\tfrac74aA,\\
 \Delta G_{00}&=eDt-\tfrac12(w-t)^2+
 A\left[\tfrac54(v^2+u^2)-\tfrac72b-\tfrac{49}{16}A\right].
\end{aligned}
$$

关键是 $w-t$ 的一次项消失。两行的对角占优余量可按下表统一分配。表中 $|t|\le3/2$，$|Dt|\le5/2$。参考矩阵的两行都要满足 $G_{pp}\ge|G_{01}|+m$。

| 正向段号 | 曲率上界 | a 的绝对值上界 | b 的绝对值上界 | 要求的 $m$ | 转移代价小于 |
|---|---:|---:|---:|---:|---:|
| 0 至 431 | 1.75 | 8 | 7 | 0.01 | 0.007073 |
| 432 至 453 | 1.5 | 4 | 4 | 0.004 | 0.003806 |

[参考条件](../../../Migration/ClockworkProfile.lean)只涉及周期函数及其导数，真实曲线的尺度关系由等速性推出。[扰动估计](../../../Migration/ClockworkMargin.lean)对任何符合这些条件的函数都适用。

## 3　只平移一次参数

对任意光滑等速曲线族，用点表示对族参数求导。设 $Z,W$ 分别为法向和切向速度。令 $\dot\theta=-W(0)/R$，同一个 $\theta$ 用于整条曲线。忽略书写中的 $x+\theta$，有

$$
 \dot v=\frac{\dot R}{k}\kappa+
 \frac Rk\left(\partial_{\ell}^2Z+\kappa^2 Z+
 (W-W(0))\partial_{\ell}\kappa\right).
$$

令 $g=R\kappa Z$，则 $W_x=\dot R+g$，周期性给出 $\langle g^2\rangle=\dot R^2+\langle W_x^2\rangle$。从基点到 $x$ 的两条互补弧上，$W$ 增量绝对值相等。两弧一起应用柯西不等式，得到

$$
 \dot R^2+\frac{|W(x)-W(0)|^2}{\pi^2}\le\langle g^2\rangle.
$$

设 $|v|\le V$，$|w|\le B$，$\langle Z^2\rangle^{1/2}\le M$，$|Z|\le F$，$|R^2\partial_{\ell}^2 Z|\le H$。代入得到

$$
 |\dot v|\le(V+\pi kB)\frac{kVM}{R}+
 \frac{H+(kV)^2F}{Rk}.
$$

[两弧估计](../../../Migration/ClockworkSplit.lean)、[平移微分公式](../../../Migration/ClockworkMoving.lean)和[点态导数界](../../../Migration/ClockworkEstimate.lean)都在 Lean 中成立。该式不用变分的三阶空间导数。它是局部导数估计，仍需给出短窗平滑界并沿启动参数积分。对控制切向输运的原函数，另有[非线性差估计](../../../Migration/ClockworkInterpolation.lean)。

## 4　为什么首次接触处可用非严格界

对每个观察点，要求存在一个相位 $\theta\in[0,2\pi]$ 使两项形状条件对整圈严格成立。[误差函数](../../../Migration/ClockworkGauge.lean)取两项归一化误差的最大值。真实解的曲率和二阶弧长导数在零时刻也[联合连续](../../../Migration/ClockworkJets.lean)。由空间圆周的紧性，严格成立是开条件。相位区间的紧性保证非严格成立是闭条件，极限相位可以不同。

假设有坏点。把闭的失败集合投影到启动参数，取最小值。对同段的观察参数 $s\le a$，当更早的启动点 $v$ 趋近 $a$ 时用 $\min(s,v)$ 逼近 $s$，从而包含斜边 $s=a$。在拼接处，前一段的末轨道与下一段的首轨道相等。每段自己左端点的初始形状由 StartsInside 提供。证明所用的[紧性与极限](../../../Migration/ClockworkContact.lean)不要求连续选取最优相位。

在这个最早的点，所有先前启动点已有严格形状界和增长估计，周长已有严格控制，当前轨道的两个形状界至少非严格成立。只要能从这些条件推出当前轨道的两项严格界，即 Improvement，就会产生矛盾。这是目前仍需完成的主要解析估计。

## 5　从同一个预算得到峰值

在时间展开中，15 个尾项给出至多 16 次的转角多项式。残差中最高五次的乘积使时间次数至多为 80。[次数证明](../../../Migration/ClockworkDegree.lean)只使用列表结构。以 $y=\cos z$ 换元后使用有限傅里叶估计，由[同一平方积分](../../../Migration/ClockworkPeakBridge.lean)得到[峰值](../../../Migration/ClockworkPeak.lean)。若一段的宽度是 $S$，原法向预算记为 $b_i$，则

$$
 S\sqrt{\operatorname{loadMass}(s)/(2\pi)}
 \le195\cdot(5/4)b_i.
$$

这里需要 Funding 的系数条件。单独知道某个一般函数的平方积分不足以推出峰值。

## 6　复验范围

从迁移项目根目录运行以下命令。第一条只用标准库与项目中的七张表。第二条再读取原始两层转角数据和辅助场数据，DIR 指包含 manifest.json、riccati_path.json 以及三个数据子目录的 unforced_release。使用默认 Python 模式以保留断言。

~~~sh
python Research/UnforcedFlow/Continuation/clockwork_margin.py
python Research/UnforcedFlow/Continuation/clockwork_margin.py --archive DIR
lake build Migration.AxiomAudit
~~~

[有理数复算](clockwork_margin.py)及其[带存档输出](clockwork_result.json)保留失败的对照试验。前后两段统一使用 $|a|\le8,|b|\le7$ 时，按上表曲率分区的测试有两行超限。使用实际辅助系数给出的末段上界 4 后，454 行均通过。原始文件的摘要和两个时间层的尾项数已核查，分别为 11 和 15。对 227 份辅助系数直接作有理数绝对值求和，足以验证表中的 $a,b$ 大小界。参考矩阵的余量仍从旧表有条件地恢复。

假设参考包络、初始偏差、热核和短窗变分估计有效，得到归一化二阶导数上界 7.123467，平移前后两种曲率误差上界分别为 0.000036779 和 0.000028182。外部复算不包含真实解，也没有给出热核估计的 Lean 证明。

[Lean 审计](ClockworkVerification.json)只认证所列定理及其前提。完成无条件迁移结论还需核实实际存档的 Covered、Checks、Funding，构造满足 Models 与 StartsInside 的参考函数，并证明上述 Improvement。
