# 用带权能量证明伴随方程的唯一性

[`Macro.adjoint_unique`](../../Migration/Carrier/Macro/AdjointUniqueness.lean) 处理第 9 节排除伴随解的步骤。证明可直接用原来的空间和时间变量。初始能量允许不定号，解可以取复值。

设 $u_1,u_2$ 在空间上为 $2\pi$ 周期函数，在时间区间 $[a,b]$ 的两端都为零，且

$$
g_i=\partial_t u_i-s_i c\,\partial_x^2u_i,\quad s_i^2=1,\qquad
\sum_i |g_i|\le C\sum_i (|u_i|+|\partial_xu_i|).
$$

两个符号独立选择。$c$ 满足微观估计已用过的光滑正速率条件。[`Field`](../../Migration/Carrier/Macro/AdjointField.lean) 列出了证明使用的正则性，包括混合导数。结论是两个分量在整个闭区间上恒为零。

## 平方恒等式

写 $w=1/c$，$M=4C^2$。[倒数估计](../../Migration/Carrier/Macro/RateReciprocal.lean)给出非负的 $T,L$，使 $w_t\ge -Tw$ 且 $wM\le L$。取

$$
k=1+M+T+L^2+L,\qquad \lambda(t)=\exp(k(t-a)).
$$

对每个分量省略下标，写 $\langle z,v\rangle=\operatorname{Re}(\bar z v)$。定义能量密度与通量

$$
\begin{aligned}
e&=-s|u_x|^2+\lambda w|u|^2,\\
F&=2s\langle u_x,u_t+\lambda u\rangle+L\langle u,u_x\rangle .
\end{aligned}
$$

[逐点配方](../../Migration/Carrier/Macro/TwoSquares.lean)保留两个非负平方。$F$ 中最后一项求导产生 $L|u_x|^2$，用来吸收低阶项。将[两个分量的估计相加](../../Migration/Carrier/Macro/SignPair.lean)得到

$$
\sum_i(\partial_t e_i+2\lambda e_i+\partial_x F_i)
\ \ge\ w\sum_i|u_i|^2 .
$$

## 为什么两端为零就够了

令 $E(t)$ 为能量密度之和在一个周期上的积分。通量的两端相消，故 $\exp(2\lambda/k)E$ 单调不减。它的两个端点值都是零，于是它恒为零。上式右端连续非负，积分为零推出逐点为零。[`rigidity`](../../Migration/Carrier/Macro/StripRigidity.lean) 单独验证了这一步。

上述结论用于满足正则性条件的伴随解。从值域的湮灭泛函导出这样的解，以及构造同时适用于两种时间范数的右逆，是另外的步骤。

## 接续证明

[两次时间积分给出连续的伴随解](../ClassicalAdjoint/README.zh.md)说明如何从抽象泛函得到逐个频率的伴随方程。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Macro.AdjointUniquenessAudit`。本组 17 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 300 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Macro/AdjointUniquenessAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Macro` 中 127 个声明，其中 77 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
