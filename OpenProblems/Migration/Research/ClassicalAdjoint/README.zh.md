# 两次时间积分给出连续的伴随解

[`Macro.Erases.classical`](../../Migration/Carrier/Macro/ClassicalAdjoint.lean) 允许任意指标集。在本问题中，一个指标记录空间频率和分量。设 $a<b$，$A_{ij}(t)$ 为连续系数，原方程的符号约定是 $y'-Ay$。设 $W_j$ 是连续时间函数上的有界复线性泛函。记

$$
If(t)=\int_a^t f(s)\,ds,\qquad S_j(q)=\sum_i W_i(q A_{ij}).
$$

只需要[两类测试](../../Migration/Carrier/Macro/Annihilation.lean)。对第 $j$ 个分量分别取常数 $1$ 和原函数 $If$，其余分量取零。若泛函在它们的像上为零，就有 $S_j(1)=0$ 和 $W_j(f)=S_j(If)$。

## 为什么出现连续函数

再次对求和中的 $W_i$ 使用原函数测试。按[连续核公式](../../Migration/Carrier/Macro/TimeKernel.lean)，

$$
I(g\,If)(t)=\int_a^b f(s)\,K_g(s,t)\,ds,\qquad
K_g(s,t)=\int_{\min(s,t)}^t g(r)\,dr .
$$

核在对角线上也连续。故可将 $S_i$ 移入积分，得到[表示公式](../../Migration/Carrier/Macro/TimeRepresentation.lean)

$$
w_j(s)=\sum_i S_i(K_{A_{ij}}(s,\cdot)),\qquad
W_j(f)=\int_a^b f(s)w_j(s)\,ds .
$$

这里的配对是复双线性的。定理显式要求对每一列 $j$，以 $\|W_i\|$、$\|S_i\|$ 和 $\|w_i\|_\infty$ 分别乘 $\|A_{ij}\|_\infty$ 时都绝对可和。于是表示公式和转置方程用到的级数都收敛。

## 两端分别从哪里来

令 $v_j=\sum_i A_{ij}w_i$。[原函数的转置](../../Migration/Carrier/Macro/BackwardsTest.lean)与[连续测试的分离性](../../Migration/Carrier/Macro/TimeSeparation.lean)给出 $w_j(t)=\int_t^b v_j(s)\,ds$。于是 $w'_j=-v_j$，且 $w_j(b)=0$。常数测试进一步给出 $w_j(a)=0$。

这一步验证了时间方向。要应用[带权能量估计](../AdjointUniqueness/README.zh.md)，还要控制频率衰减并重建空间导数。

## 接续证明

[从一阶频率增益到伴随解的空间正则性](../VanishingColumns/README.zh.md)补上列可和性、频率衰减与空间重建。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Macro.ClassicalAdjointAudit`。本组 12 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 311 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Macro/ClassicalAdjointAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Macro` 中 248 个声明，其中 171 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
