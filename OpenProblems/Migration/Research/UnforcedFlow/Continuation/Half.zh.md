# 从半个时间区间估计真实解的变分

[一般估计](../../../Migration/HalfSmoothing.lean) · [真实轨道的变分](../../../Migration/HalfRestart.lean) · [分段参考路径的结论](../../../Migration/HalfFinal.lean) · [审计](HalfVerification.json)

固定观察时刻，改变从参考曲线启动自由弹性流的时刻。记这族曲线的法向变分为 $Z$。比较曲率要估计 $Z$ 和它的二阶导数。若先估计整个时间区间上的积分，方程的低阶项在起点附近含有负幂，热核导数在终点附近也含有负幂。这次改用一个带时间权重的最大值。在每次估计时从区间中点重新开始，便可以分别处理两端。

## 一个与具体曲线无关的四阶方程估计

设实值函数 $z$ 在周长为 $2\pi$ 的圆周上满足

$$
 z_t=-z_{xxxx}+g,\qquad
 |g|\le 10r^2|z_{xx}|+41r^3|z_x|+132r^4|z| .
$$

假设 $r\ge3$、$0<b-a\le(9r)^{-4}$，在 $[a,b]$ 上 $\langle z^2\rangle\le M^2$ 且 $M\ge0$，尖括号表示圆周平均。[EnergyPath](../../../Migration/HalfEmission.lean) 给出正则性及傅里叶方程的准确表述。若有逐点方程及空间导数的联合连续性，可直接使用 [strong_modes](../../../Migration/HalfModes.lean)。对 $a<t\le b$ 有

$$
 (t-a)^{1/8}|z(t,x)|\le 2M,\qquad
 (t-a)^{5/8}|z_{xx}(t,x)|\le 2M.
$$

**证明。** 令 $J$ 为上面两个左端在闭时间区间及一圈空间上的最大值。若 $J>0$，它在某个 $t>a$ 处达到。写 $d=t-a,\ \lambda=d^{1/8}$。在 $a+d/2\le s\le t$ 上，

$$
 \lambda |z|\le \tfrac98 J,\qquad
 \lambda^5|z_{xx}|\le \tfrac85 J.
$$

这里用到 $2^{1/8}<9/8,\ 2^{5/8}<8/5$。[取最大值及时间比较](../../../Migration/HalfMaximum.lean)。步长 $\lambda^2$ 的中心差分给出 $\lambda^3|z_x|\le(9/8+4/5)J\le2J$。因 $r\lambda^2\le1/9$，在这半段上

$$
 |g|\le\frac{r^2J}{\lambda^5}
 \left(10\cdot\tfrac85+41\cdot\tfrac29+132\cdot\tfrac{9}{8\cdot81}\right)
 \le27\,r^2J/\lambda^5 .
$$

这一步[只用系数的绝对值](../../../Migration/HalfCoefficient.lean)，没有对移动系数求导。

从中点到 $t$ 使用[四阶热方程的积分估计](../../../Migration/MildWindow.lean)。中点的初项只用均方界 $M$，源项用刚得到的上界。由[圆周热核常数](Kernel.zh.md)，有

$$
\begin{aligned}
 \lambda |z(t,x)| &\le
 \frac{32}{25}\frac98 M+\frac75\frac{27}2r^2\lambda^4 J
 \le \frac{36}{25}M+\frac7{30}J,\\
 \lambda^5|z_{xx}(t,x)| &\le
 \frac{12}{25}\frac85 M+\frac{41}{50}\cdot54r^2\lambda^4 J
 \le \frac{96}{125}M+\frac{41}{75}J .
\end{aligned}
$$

第二行只用了 $2\sqrt{d/2}\le2\sqrt d$。[标量计算](../../../Migration/HalfScalar.lean)表明，若 $J>2M$，两个右端都小于 $J$，与取到最大值矛盾。

## 为什么能用于真实解

在每条真实轨道上取常速坐标 $x$ 和自然时间 $\sigma$，写 $dt=R^4d\sigma$。这里 $t$ 表示物理时间，$R$ 为该轨道的速度。变分先在固定的物理观察时刻计算，再进入各自的自然时间。若 $v=\theta_x,\ w=\theta_{xx},\ j=\theta_{xxx}$，$U$ 为[转角方程中的切向速度](Mild.zh.md)，则

$$
 Z_\sigma=-Z_{xxxx}-\tfrac52v^2 Z_{xx}+(U-5vw)Z_x
 -(3w^2+4vj+\tfrac32v^4)Z .
$$

[切向分量的恢复](../../../Migration/HalfTangent.lean)从位置相同推出速度相同，只在自然时间的开区间内求导。[变分方程](../../../Migration/HalfRhs.lean)使用已经校正物理观察时间的法向场。在严格正时间区间，变分来自[光滑曲线族](../../../Migration/HalfPhysical.lean)。将估计的左端点从右侧移回启动时刻时只需权重连续，见 [jacobi_window](../../../Migration/HalfRestart.lean)。因此结论并不要求启动时刻的二阶变分导数已有一致上界。

[较长时间窗的参考条件](../../../Migration/HalfWide.lean)在 $4\le r\le300$ 时给出
$|v|\le2r,\ |w|\le2r^2,\ |j|\le12r^3,\ |U|\le21r^3$。
[代入变分方程](../../../Migration/HalfLower.lean)得到上面的 $10,41,132$。取物理年龄 $t>0$，由于 $7\le R\le16$，可以保证自然时间至少经过了 $t/16^4$。因此取

$$
 \lambda=\min\{t/16^4,(9r)^{-4}\}^{1/8}
$$

就有足够长的时间窗。该窗口所用的物理时间至多 $16^4(9r)^{-4}$。前一阶段的[有理数复算](mild_result.json)也包含这项较宽的筛选，具体参考上界仍需核实。

## 物理变分的均方界从哪里来

用倒序指标 $j$ 表示启动段，$i\le j$ 表示观察段，$a$ 表示启动参数，$S_l$ 表示各段的参考时间宽度。令 $r=k_i$，$L_j(a)$ 为未除周期的物理法向残差平方积分。取

$$
 D=\sqrt{L_j(a)/(2\pi)}\,
 \exp\!\left(1.005\sum_{l=i}^{j} S_l k_l^4\right),\qquad M=\tfrac25D .
$$

只要启动时刻的各观察切片已经满足严格曲率界和长度界，参考矩阵与曲率界便给出[截至观察时刻的变分能量估计](../../../Migration/HalfSuffix.lean)。即使只走了首尾段的一部分，也可计入这两段的全长。观察时刻之后的段不计。再用 $R\ge7$ 以及 $7(2/5)^2\ge1$，就得到[所需均方界](../../../Migration/HalfAmplitude.lean)。

[Plan.jacobi_bounds](../../../Migration/HalfFinal.lean) 合并这些结果，同时给出 $|Z|\le 2M/\lambda$、$|R^2\partial_s^2 Z|\le 2M/\lambda^5$ 和相应几何量的界。这里 $s$ 为弧长。此定理仍以统一参考矩阵、参考窗口条件、先前启动的严格界等为前提。证明具体曲线迁移还须沿启动参数累计误差，验证参考路径的有限输入并完成首次接触论证。
