# 从分部积分到连续的时间截面

[主定理 full_charts](../../LengthGrowth/ActualFlow/EdgeFull.lean) 给[两个半轴求解器](EvenEndpoint.md)补上逐时刻成立的空间迹，并证明右端的零初值。下文所有时间函数都已乘上指数权重 $e^{\eta t}$。

## 三个观测，同一个证明

记 $V$ 为满足一组端点条件的四阶空间导数图像，$Jd=d_0$。设 $p\in L^2(\mathbb R;V)$，且 $(Jp)'=v\in L^2(\mathbb R;H)$ 为弱导数。对 $B,K:V\to H$ 只要求

$$
 \langle Bd,Be\rangle=\langle Jd,Ke\rangle .
$$

则 $Bp$ 有唯一连续代表，并满足

$$
 \sup_t\|Bp(t)\|_H^2\le 2\|v\|_{L^2_t H}\,\|K\|\,\|p\|_{L^2_t V}.
$$

[EdgeGreen](../../LengthGrowth/ActualFlow/EdgeGreen.lean) 证明两种端点条件都允许如下选择，且 $\|K\|\le 1$。

| 所求分量 $Bd$ | 转移导数后 $Ke$ |
| --- | --- |
| $d_0$ | $e_0$ |
| $d_1$ | $-e_2$ |
| $d_2$ | $e_4$ |

关键在于对两条不同的空间函数分部积分。先相减，再求时间导数。

$$
 \|Bd\|^2-\|Be\|^2
 =\operatorname{Re}\langle Jd-Je,Kd+Ke\rangle.
$$

只需第零分量关于时间可微，另一项连续即可。对连续的近似曲线积分，用柯西不等式就有上面的界。两条近似曲线的差也服从同一个界，所以三个观测都一致收敛。全程不需估计 $p_1$ 或 $p_2$ 的时间导数。

## 从弱解到逐时刻的代表

1. [EdgePrimitive](../../LengthGrowth/ActualFlow/EdgePrimitive.lean) 用紧支测试函数和有限三角形上的积分换序，证明任意实 Banach 空间中满足上述弱导数条件的函数都有连续原函数代表。
2. [EdgeAverage](../../LengthGrowth/ActualFlow/EdgeAverage.lean) 证明时间平移平均在 $L^2$ 中强收敛。平均在图像空间中进行，保持端点条件。
3. [EdgeEnergy](../../LengthGrowth/ActualFlow/EdgeEnergy.lean)、[EdgeLimit](../../LengthGrowth/ActualFlow/EdgeLimit.lean) 和 [EdgeTrace](../../LengthGrowth/ActualFlow/EdgeTrace.lean) 将估计从连续时间平均传递到弱解。
4. [EdgeH2](../../LengthGrowth/ActualFlow/EdgeH2.lean) 与 [EdgeSpatial](../../LengthGrowth/ActualFlow/EdgeSpatial.lean) 证明了零至二阶导数的时间连续性、逐时刻的空间弱导数关系和低阶端点条件。高阶边界迹仍按几乎处处的时间理解。

对求解器输出 $p,q$ 有 $v=q+\eta Jp$。写 $U(t)=(p_0,p_1,p_2)(t)$ 表示连续代表，在三个分量取最大值的范数下，

$$
 \|U(t)\|\le\|q\|_{L^2_t H}+(1+|\eta|)\|p\|_{L^2_t V}.
$$

[EdgeLinearTrace](../../LengthGrowth/ActualFlow/EdgeLinearTrace.lean) 将每一时刻的取值写成作用于外力的有界实线性算子，且上界与时间无关。输入的实部投影固定所有实数据。

## 右端为什么自动满足零初值

在 $t\le0$ 上，右端外力为零。由平方恒等式，$\eta\le7/16$ 时，$\operatorname{Re}\langle Jp,v\rangle\le0$。[EdgeCausal](../../LengthGrowth/ActualFlow/EdgeCausal.lean) 对弱解的连续代表证明

$$
 \|Jp(t)\|^2-\|Jp(s)\|^2
   = 2\int_s^t\operatorname{Re}\langle Jp(r),v(r)\rangle\,dr .
$$

若在某个非正时刻范数为正，则在其左边整条半轴上都不小于该正数，与平方可积矛盾。[EdgeDissipation](../../LengthGrowth/ActualFlow/EdgeDissipation.lean) 与 [EdgeInitial](../../LengthGrowth/ActualFlow/EdgeInitial.lean) 将结论传给空间导数，得到右端 $U(t)=0$ 对所有 $t\le0$ 成立。这个耗散条件没有用于左端的实际线性化。

这证明了[研究稿](LogarithmicClosedFlow.md)式（10）需要的两个固定半轴估计，以及第 4 节右端的初值结论。移动区间上的拼接和非线性存在性仍需另外验证。

[本次 Lean 审计记录](TimeTraceVerification.json)
