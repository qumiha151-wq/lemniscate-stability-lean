# 在一个固定参数点计算高度

[Lean 结论](../../../Migration/PointFinal.lean) · [误差传播](../../../Migration/PointHeight.lean) · [半径控制](../../../Migration/PointBand.lean) · [转角残差](Discount.zh.md) · [公理审计](PointVerification.json)

取 $s$ 为从该段末端反向计的归一化时间。在 [27 项精确闭合初值](Seed.zh.md) 与 [六频率终点区域](Target.zh.md) 之间，只需从转角计算两个标量。第一个是半径，第二个是固定标签 $x=0$ 的高度。它们可以用两个一元多项式 $r_i(s),z_i(s)$ 比较。整个计算中，无需在各个时刻对 $\sin f$ 或 $\cos f$ 做空间积分。

## 半径

设 $W=f_{xx}^2-f_x^4/2$。精确参考半径 $\rho$ 满足 $\rho'=\rho\langle W\rangle$。对贯穿各段、在接缝连续的试探函数 $r$，要求

$$
 r_{\rm start}=8,\quad 7.6\le r\le14.9,\quad r_{\rm end}\le8.69,\qquad
 S_i|r'-r\langle W\rangle|\le10^{-10}.
$$

用 $r\ge7.6$ 除去微分不等式中的半径，即得每段的对数误差增量至多为 $2\times10^{-11}$。累加 454 段小于 $10^{-8}$，从而 $|\rho-r|\le 2\times10^{-7}$。这同时推出了各段和观测终点的半径条件。

## 高度

记 $D$ 为去均值后的零均值周期原函数。定义向前演化时的两个速度分量
$$
 \alpha=DW-f_xf_{xx},\qquad \beta=-(f_{xxx}+f_x^3/2).
$$
这里使用的是等弧长参数。在 $x=0$ 处令 $q=f(s,0)+\pi/2$，设 $|q|\le3$。竖直速度除以半径为 $V=\beta\sin q-\alpha\cos q$。将
$$
 P(q)=\sum_{j=0}^{23}(iq)^j/j!,\qquad \widehat V=\beta\operatorname{Im}P(q)-\alpha\operatorname{Re}P(q)
$$
代入时，两分量的三角函数误差各自不超过 $10^{-10}$。[多项式余项](../../../Migration/PointTaylor.lean)与 $|\alpha|+|\beta|\le16K_i^3$ 给出 $|V-\widehat V|\le16K_i^3\,10^{-10}$。

为何可以只用这个标签？精确参考速度除以半径再加上向前的弹性速度，得到一个均值为零的误差场 $M$。它的空间导数正是将转角残差乘以单位法向量后再去均值的结果。如果残差的空间均方根至多为 $A>0$，对 $M(y)-M(0)$ 积分便得
$$
 |M(0)|\le 4\pi A\le14A .
$$
[这个估计](../../../Migration/PointError.lean)不要求知道转角残差的逐点空间上界。

高度比较函数 $z$ 在接缝处可取连续。要求
$$
 z_{\rm start}\ge0.05652428,\quad
 z_{\rm end}\le-2.811,\quad
 S_i|z'+r\widehat V|\le7\times10^{-7}.
$$
[起始基点高度](../../../Migration/PointStart.lean)在 $[0.05652427,0.05652428]$ 内。由网格条件 $16S_iK_i^3\le1$，上述半径和角度近似带来的误差很小。合并转角残差推出的 $M$ 界，得每段对高度上界的损失至多 $2\times10^{-6}$。因此终点基点高度至多为 $-2.811+0.000908<-2.81$。

## 结论及范围

[主定理](../../../Migration/PointFinal.lean)中，给定满足 [Travel](../../../Migration/PointRoute.lean) 和 [Errors](../../../Migration/DiscountData.lean) 的角函数，以及满足上述 [ScaleTest](../../../Migration/PointScale.lean) 和 [PointTest](../../../Migration/PointFinal.lean) 的两个标量函数，就得到同一条全时真实流的两个严格分离的时间截面。证明允许试探函数分段可微。这些是可以直接用于多项式的条件，未限定次数。尚待核验一组同时满足这些条件的具体函数。
