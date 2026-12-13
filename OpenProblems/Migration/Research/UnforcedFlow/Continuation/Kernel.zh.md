# 圆周热核的解析估计与统一迁移判据

[新的迁移定理](../../../Migration/KernelFinal.lean)仍有前提。[圆周热核的八个常数](../../../Migration/KernelPeriodic.lean)已经在 Lean 中独立证明。它们不依赖候选曲线、有限频率截断或 Gamma 函数数值。下文将一般估计、应用和待证部分分开。

## 一条适用于一般频率函数的不等式

设实函数 $f$ 连续可微，$P=\int_{\mathbb R} f^2$ 和 $Q=\int_{\mathbb R}(f')^2$ 有限。设 $0<h\le1/25$，连续函数 $F$ 在周期为 $2\pi$ 的圆周上的傅里叶系数为 $a_n=f(hn)$。写 $\langle\cdot\rangle$ 表示一圈平均，$M=P+(P+Q)/50$。则

$$
 h\langle|F|^2\rangle\le M,\qquad
 \langle|F|\rangle^2\le\frac35 M+\frac5{12}Q.
$$

这就是 [multiplier](../../../Migration/KernelControl.lean)。证明只需三步。

1. 对长为 $h$ 的区间 $[a,b]$，将 $(x-(a+b)/2)f(x)^2$ 求导并积分。用 $2|ff'|\le f^2+(f')^2$，得
   $$
   \tfrac h2(f(a)^2+f(b)^2)\le\int_a^b f^2+\tfrac h2\int_a^b(f^2+(f')^2).
   $$
   由柯西不等式，$(f(b)-f(a))^2\le h\int_a^b(f')^2$。沿整条实轴的相邻区间[求和](../../../Migration/KernelMesh.lean)，得到 $h\sum a_n^2\le M$ 和 $D=\sum(a_{n+1}-a_n)^2\le h Q$。帕塞瓦尔等式给出第一条结论。

2. 对 $0\le q<1$，乘以 $1-qe^{ix}$。利用[系数平移](../../../Migration/KernelShift.lean)，以及求和后两个平方项的抵消，有
   $$
   \langle |(1-qe^{ix})F|^2\rangle
   =(1-q)^2\sum a_n^2+qD.
   $$
   [核验恒等式](../../../Migration/KernelDifference.lean)。又由[显式反正切原函数](../../../Migration/KernelPoisson.lean)，$\langle|1-qe^{ix}|^{-2}\rangle=(1-q^2)^{-1}$。加权柯西不等式将左侧从下方控制为 $(1-q^2)\langle|F|\rangle^2$。

3. 取 $\lambda=3h/5$ 和 $q=(1-\lambda)/(1+\lambda)$，得
   $$
   \langle|F|\rangle^2\le \lambda\sum a_n^2+
   \frac{1-\lambda^2}{4\lambda}D\le\frac35M+\frac5{12}Q.
   $$
   [权重的选择](../../../Migration/KernelChoice.lean)同时消去了两处依赖 $h$ 的因子。

## 四阶热核

令 $h=\tau^{1/4}$，$f_m(y)=y^m e^{-y^4}$，$K_{m,h}(x)=\sum_{n\in\mathbb Z}f_m(hn)e^{inx}$。这对应 $h^m\partial_x^m e^{-\tau\partial_x^4}$ 的卷积核，略去模为 1 的常数 $i^m$。已经验证[级数绝对可和](../../../Migration/KernelSummable.lean)、[连续性与逐项恢复系数](../../../Migration/KernelSeries.lean)。记

$$
 I_j=2\int_0^\infty y^j e^{-2y^4}\,dy.
$$

对 $y^{j+1}e^{-2y^4}$ [分部积分](../../../Migration/KernelRecurrence.lean)得到 $I_{j+4}=(j+1)I_j/8$。只需估计两个基础积分。在 $[0,1]$ 上以 $1-z+z^2/2-z^3/6+z^4/24$ 控制 $e^{-z}$，其中 $z=2y^4$。两项半轴积分的[首段上界](../../../Migration/KernelHead.lean)分别是 $7547/9945$ 和 $11563/65835$。在 $[1,\infty)$ 上用 $y^3 e^{-2y^4}$ 同时控制两个被积函数，其[积分](../../../Migration/KernelTail.lean)为 $e^{-2}/8<1/56$。所以

$$
 I_0\le1.554,\qquad I_2\le0.387 .
$$

由[各阶函数和导数的平方积分](../../../Migration/KernelSymbol.lean)，得到下表。末两列分别控制 $\langle |K_{m,h}|\rangle$ 和 $\sqrt{h\langle |K_{m,h}|^2\rangle}$。

| $m$ | $P$ | $Q$ | $A_m$ | $B_m$ |
|---:|---:|---:|---:|---:|
| 0 | $I_0$ | $6I_2$ | 1.40 | 1.28 |
| 1 | $I_2$ | $5I_0/4$ | 1.04 | 0.66 |
| 2 | $I_0/8$ | $13I_2/4$ | 0.82 | 0.48 |
| 3 | $3I_2/8$ | $21I_0/32$ | 0.73 | 0.42 |

卷积使用圆周平均。对连续周期函数 $g$，[作用在函数上的估计](../../../Migration/KernelAction.lean)给出 $|(K*g)(x)|\le A_m\|g\|_\infty$ 以及 $h|(K*g)(x)|^2\le B_m^2\langle|g|^2\rangle$。恢复未缩放的空间导数时须乘回 $h^{-m}$。

## 迁移问题中可以统一哪些条件

沿用[单基点平移和消去一次项的配方](Clockwork.zh.md)。设 $v,w$ 为缩放曲率和它的一阶缩放弧长导数，$u,t$ 为参考值。若 $|v-u|\le 0.00002$、$|Dw|\le6$、$|Dt|\le2.5$，用步长 $1/460$ 的[中心差分](../../../Migration/KernelSlope.lean)得 $|w-t|\le0.019$。所有时间段现在可以共用

$$
 |u|\le1.75,\quad |t|\le1.5,\quad |a|\le8,\quad |b|\le7,\quad m=0.004.
$$

这里 $a,b$ 是辅助场，$m$ 表示参考矩阵两行的对角占优余量。新界使两行各自的损失至多为 $0.0037395$ 和 $0.001095$。[统一矩阵引理](../../../Migration/KernelMargin.lean)与[曲率增长率](../../../Migration/KernelModel.lean)已接入[统一的首次接触判据](../../../Migration/KernelUniform.lean)。证明允许逐观察点选取相位。其[一般延拓定理](../../../Migration/KernelGate.lean)允许使用其他开条件和闭条件。

## 待证部分与复算

[有理数复算](kernel_margin.py)在 454 个半段上代入上述常数，核对窗口长度满足 $h\le1/25$。正向第 437 段有最大的曲率差上界 0.000018703，正向第 160 段有最大的二阶导数上界 5.892022。参考矩阵余量的条件下界为 0.00415450，最小处在正向第 446 段。这里 $h$ 是圆周四阶热核使用的时间四次根，与存档文件中表示半段宽度的变量不同。

这些数值仍以参考曲率和矩阵余量、启动偏差、变分方程在短时间区间上的估计为前提。**上述热核卷积界只完成了平滑估计的一部分。** 还需要从真实解写出对应的积分方程，控制变系数项、跨段和不同起点的累积误差，并核验实际存档满足全部输入条件，才能消去总定理中的严格改进前提。

在迁移项目根目录运行下列命令。第一条使用标准 Python 库。第二条附加核验两层角数据和 227 个辅助场文件，DIR 的结构与 [Clockwork.zh.md](Clockwork.zh.md) 相同。默认模式请保留 Python 断言。

~~~sh
python Research/UnforcedFlow/Continuation/kernel_margin.py
python Research/UnforcedFlow/Continuation/kernel_margin.py --archive DIR
lake build Migration.AxiomAudit
~~~

[带存档的复算输出](kernel_result.json) · [Lean 审计记录](KernelVerification.json)
