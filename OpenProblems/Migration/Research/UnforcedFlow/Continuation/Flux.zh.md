# 一个转角残差同时控制闭合和法向速度

[条件定理](../../../Migration/FluxFinal.lean) · [有限系数检验](../../../Migration/FluxCertificate.lean) · [半径与高度](Local.zh.md) · [条件预算复算](flux_budget.py) · [复算结果](flux_result.json)

研究自由弹性流下的整条闭曲线能否从上半平面移动到下半平面。参考路径不必精确满足演化方程，但要知道从它出发的真实解最终偏离多少。这里处理进入稳定性估计之前的法向速度误差。核心是保留一个均值和一个零均值原函数，二者消耗同一份平方积分。

**本次证明的范围。** Lean 的 [Archive.Funding.strict](../../../Migration/FluxFinal.lean) 已将参考曲线的法向误差条件替换为有限级数上的不等式。此前的平均方向与能量条件、尺度与中心条件也有有限系数判据。具体存档满足全部条件的 Lean 实例仍缺失。从各时刻重新出发的真实解所需的 [Panel.Tube](../../../Migration/LabelPath.lean) 仍是独立的动力学假设。

## 从转角方程取出两个正交部分

时间参数 $s$ 沿一段从物理终点向起点增加，宽度为 $S$，空间参数 $x$ 的周期为 $2\pi$。尖括号表示归一化空间平均，$D$ 表示先减去平均再取零均值周期原函数。写

$$
T=e^{if},\quad N=iT,\quad g=\langle T\rangle,\quad
v=f_x,\quad w=f_{xx},\quad j=f_{xxx}.
$$

令 $H=w^2-v^4/2,\ L=\langle H\rangle,\ U=DH-vw,\ R=\langle UT\rangle$。由[转角重建](Scalar.zh.md)，$Z=DT$，半径与中心满足 $\rho_s=\rho L,\ C_s=-\rho R$。本段的参考曲线 $Y=C+\rho Z$ 自动闭合，逆向速度除以半径为

$$
V_0=-R+LZ+Z_s .
$$

正向未作闭合修正的速度场为 $V_1=UT-(j+v^3/2)N$。定义角方程右侧与逆向残差

$$
\Phi=-f_{xxxx}-\tfrac52v^2 w+v\,DH,\qquad r=f_s+\Phi.
$$

[速度的空间导数](../../../Migration/AngularFlux.lean) 给出 $(V_1)_x=-LT+\Phi N$。另一方面 $Z_x=T-g$，故

$$
(V_0+V_1)_x=Nr-(Lg+g_s).
$$

周期积分立即给出 $Lg+g_s=\langle Nr\rangle$。由于 $\langle V_1\rangle=R$，而 $\langle Z\rangle=\langle Z_s\rangle=0$，原函数的积分常数也已确定。于是有两个精确恒等式

$$
(\rho g)_s=\rho\langle Nr\rangle,\qquad V_0+V_1=D(Nr).
$$

[混合偏导](../../../Migration/FluxDerivative.lean) · [速度平均值](../../../Migration/FluxMean.lean) · [原函数恒等式](../../../Migration/FluxSplit.lean) · [带半径的平均方向](../../../Migration/FluxClosure.lean)

记 $\|z\|_2^2=\langle |z|^2\rangle$。空间傅里叶常数项给出闭合变化率。其余各项除以 $ik$，由于 $|k|\ge1$，范数不会增加。因此

$$
|\langle Nr\rangle|^2+\|V_0+V_1\|_2^2\le\|r\|_2^2 .
$$

这是 [split_energy](../../../Migration/FluxSplit.lean) 的内容。它利用 $|N|=1$，无需对法向量作傅里叶截断。

## 用三次多项式逐段传递闭合误差

设 $A^2\ge S\int_0^S \|r\|_2^2\,ds$。柯西不等式给出任意部分时段的 $\int\|r\|_2\,ds\le A$。若本段物理起点满足 $\rho(S)|g(S)|\le m$，则对整段

$$
\rho(s)|g(s)|\le m+\rho_+ A=:m',\qquad
m'\le \rho_- G\ \Longrightarrow\ |g(s)|\le G.
$$

其中 $\rho_\pm$ 来自[尺度三次多项式](../../../Migration/ScalarTable.lean)的最大和最小控制值 $E_\pm$，

$$
\rho_- =8(1+(E_--0.01)/4)^4,\qquad
\rho_+ =8/(1-(E_++0.01)/4)^4.
$$

这是将 $1+z\le e^z$ 用于四分之一的对数尺度，再取四次方得到的有理包络。累计对数误差至多 $454/50000<0.01$。每次移入下一段，传递 $m'$，保留实际尺度的变化。物理起点可用 $8\cdot31/10^{34}$，因为 [Lean 已验证的初始均值](../../../Migration/InitialMeanFinal.lean) 更小。[逐段下界](../../../Migration/FluxFloor.lean) · [传递](../../../Migration/FluxRow.lean) · [全部接缝](../../../Migration/FluxWire.lean)

## 从角度估计到物理误差

在 $G\le1/100$ 下，设 $V,W,J$ 分别控制 $|v|,|w|,|j|$。对闭合后的切向 $T-g$，令 $N_c=i(T-g)/|T-g|$，$F_c$ 为单位尺度下的弹性力。由[投影误差](../../../Migration/FluxProjection.lean)

$$
|\langle V_0,N_c\rangle_{\mathbb R}-F_c|
\le |V_0+V_1|+G\,K,
$$

$$
K=7J+16VW+12V^3+1.02\{16(W^2+V^4/2)+VW\}.
$$

括号下标 $\mathbb R$ 表示实内积。记 $M(s)$ 为左端误差的平方乘 $|T-g|$ 后在一个空间周期的非归一化积分。先对空间再对时间用平方范数的三角不等式，[逐时刻估计](../../../Migration/FluxMass.lean) 和 [时间平方积分](../../../Migration/FluxRms.lean) 给出

$$
S\,\rho_+^3 \int_0^S M(s)\,ds
\le 2\pi\,\rho_+^3(1+G)(A+SGK)^2 .
$$

因此只需把右端除以 $2\pi$ 后与 $(5b_i/4)^2$ 比较，$b_i$ 是原有[载荷表](../../../Migration/LabelLoad.lean)的第 $i$ 行。整段使用同一组 $A,G,V,W,J$。没有要求物理曲线的局部误差处处极小。

## 只对一个实多项式求平方平均

令 $y=1-2s/S$，$f=\pi+\operatorname{Re}F(y,x)$。由于 $S f_s=-2\operatorname{Re}F_y$，

$$
S r=-2\operatorname{Re}F_y+S\Phi .
$$

[loadS](../../../Migration/FluxPolynomial.lean) 对完整角系数构造这个有限级数，其对输入系数的次数不超过五。取实部平方，提取空间零频，记所得时间多项式为 $\sum_m c_m y^m$。由[积分公式](../../../Migration/FluxIntegral.lean)和[换元恒等式](../../../Migration/FluxMoment.lean)，

$$
S\int_0^S\|r\|_2^2\,ds=\sum_m c_m\frac{1-(-1)^{m+1}}{2(m+1)} .
$$

只剩偶次项，系数权重为 $1/(m+1)$。原始角度的时间次数至多为 16，因此残差至多为 80 次，平方至多为 160 次。这里没有用 [Local](Local.zh.md) 中较粗的截断角度，四阶导数会放大高频误差。

对于三个导数界，另给出可选的[平方和判据](../../../Migration/FluxSquare.lean)。若 $p$ 为待估计的实部，$a,b$ 为辅助级数的实部，则 $p^2\le p^2+a^2+(1-y^2)b^2$。合并右端同类项后，系数模之和不超过目标上界的平方即可。两个辅助级数可以因段而异，也允许为零。

## 检验已有数值预算

在本目录以标准 Python 3 运行 `python flux_budget.py`。它读取原七张表，核对时间网格、454 个载荷分子及三次多项式控制点，全程使用有理数比较。下面数字都以原有 $A,V,W,J$ 是有效上界为前提。允许的最大比为 $1.25$，比值取平方根后报告。

| 方法 | 最大比的上界 | 超出预算的段数 |
|---|---:|---:|
| 逐段半径与平方范数三角不等式 | 1.134699 | 0 |
| 所有段统一用半径下界 7.5 | 1.973880 | 283 |
| 把 $(a+b)^2$ 放宽为 $2a^2+2b^2$ | 1.604707 | 412 |

主估计的最紧一段是正向 $i=401$，逆向 $j=52$。可见分别保留每段的半径和直接使用平方范数对本组数据很重要。[结果](flux_result.json)还包括其他常数和负阶范数的探索性比较，均未作为主定理的证明输入。

**边界。** 脚本复算的是有理预算，没有从完整存档重新证明每段的 $A,V,W,J$。有限判据、逐行实数据和真实流仍有不同的核验状态。具体的角度残差矩、三组导数上界及两项先前系数条件尚未全部在 Lean 中实例化。真实流增长条件也尚未解除。[Lean 审计记录](FluxVerification.json)只陈述已核验的声明和公理依赖。
