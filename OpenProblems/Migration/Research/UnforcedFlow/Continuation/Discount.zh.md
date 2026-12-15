# 用转角方程的同一个残差控制闭合和位置

[参考数据](../../../Migration/DiscountData.lean) · [闭合估计](../../../Migration/DiscountClosure.lean) · [比较定理](../../../Migration/DiscountRoute.lean) · [多项式推论](../../../Migration/DiscountFinal.lean) · [公理审计](DiscountVerification.json)

## 输入

取 [27 项初值](Seed.zh.md) 的精确根 $a$。从段号 $453$ 到 $0$ 演化，每段的局部参数 $s$ 从 $S_i$ 减至 $0$。只需指定转角 $f_i(s,x)$、时长 $S_i>0$ 和导数尺度 $K_i$。初始转角准确匹配，接缝上转角相等，段内允许有闭合误差。用[精确积分](../../../Migration/DiscountTrace.lean)从初值恢复半径、中心和物理时钟。每一段都沿用上一段积分得出的值。

[参考路径条件](../../../Migration/DiscountData.lean)包括 $4\le K_i\le263$、$7.5\le\rho\le15$、[反射对称和三个曲率估计](Direct.zh.md)，以及[六频率终点区域](Target.zh.md)。网格满足
$$
 1/160\le S_i K_i^4,\quad
 b_i=1.005 S_iK_i^4\le1/4,\quad
 0.9 K_i\le K_{i+1}\le K_i/0.9 .
$$
中间隔一个完整时间段时，物理时间至少相隔 $3000 S_{i+1}$，已经超过曲率比较所需的短时间窗。因此只检查相邻尺度就能处理连续时间窗，见[间距估计](../../../Migration/DiscountMesh.lean)。

## 闭合控制

令 $\delta_i$ 为转角方程的残差，$D_i(s)=\langle\delta_i^2\rangle^{1/2}$。从终点倒推允许误差
$$
 u_i=10^{-19}\exp\Big(-\sum_{j<i}b_j\Big),\qquad
 e_i=b_i u_{i+1}.
$$
要求
$$
 S_i\int_0^{S_i}D_i(s)^2\,ds\le e_i^2,\qquad
 S_i D_i(s)\le 195e_i .
$$
这两项检测的是同一个函数。如果用时间多项式和空间三角多项式表示转角，且残差的时间次数至多为 $80$，第二项由第一项推出，第一项恰是有限系数的一个二次矩。更高次数也可直接使用原来的两项条件。

令 $g=\langle e^{if}\rangle$。几何恒等式给出 $|(\rho g)'|\le\rho D_i$，故单段中 $\rho g$ 的变化量至多为 $15e_i$。由 $1+b_i\le e^{b_i}$ 得
$$
 u_{i+1}+e_i\le u_i.
$$
初始曲线精确闭合。逐段相加得到 $|\rho g|\le 15u_i$，进而 $|g|\le 3u_{i+1}$。无须单独验证每一段的平均方向。

## 传到真实曲线

[法向误差估计](../../../Migration/DiscountMass.lean)给出
$$
 \mathrm{loadMass}_i(s)\le 2\pi(10^5 u_{i+1} K_i^4)^2.
$$
利用 $u_{i+1}^2\exp(2\sum_{j\le i}b_j)=10^{-38}$，得到[加权平方积分界](../../../Migration/DiscountIntegral.lean)。它和峰值界一起满足[法向比较定理](Direct.zh.md)的要求。

所以在上述条件下，有一条真实全时演化从每一点高度至少 $1/100$ 的曲线出发，在某个正时刻每一点高度严格小于 $-1/1000$。Lean 已证明这个条件命题。新初值到终点区域的具体转角路径及其估计仍待核验。旧路径的外部验证不能充当这条新路径的证明。
