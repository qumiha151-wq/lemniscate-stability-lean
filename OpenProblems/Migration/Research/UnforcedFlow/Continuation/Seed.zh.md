# 用 27 个奇频率给出精确闭合的初值

[无条件的全时解](../../../Migration/SeedGlobal.lean) · [闭合参数](../../../Migration/SeedUnique.lean) · [通往迁移的条件定理](../../../Migration/SeedFinal.lean) · [公理审计](SeedVerification.json)

上一次给出的[短公式](Direct.zh.md)最初来自数值搜索。这里单独证明两件事。第一，规定的小区间内恰好有一个闭合参数。第二，得到的曲线是光滑闭浸入，速度恒为 $8$，最低点不低于 $1/100$，从它出发存在定义在整个正时间半轴的自由弹性流。上述结论均已由 Lean 验证。

## 闭合参数由一个标量方程决定

取 [data 中的 27 个整数三元组](../../../Migration/SeedTables.lean)，定义

$$
 q(x)=2^{-20}\sum_{(k,c,s)\in\mathrm{data}}(c\cos kx+s\sin kx),\qquad
 q_a(x)=q(x)-a\sin x,\qquad |a|\le 10^{-5}.
$$

所有频率都是奇数，故 $q_a(x+\pi)=-q_a(x)$，复数 $F(a)=\langle e^{iq_a}\rangle$ 的虚部恒为零。尖括号表示一圈的平均值。曲线的实际转角是 $\phi=q_a-\pi/2$，只需解 $F(a)=0$。

用一条复三角多项式 $P$ 比较整个参数区间。它的系数分母为 $2^{52}$。验算下面两条界就可得到 $\|P-e^{iq}\|_\infty\le10^{-7}$。

$$
 |P(0)-e^{iq(0)}|\le10^{-9},\qquad
 \|P'-i q' P\|_\infty\le10^{-8}.
$$

理由是乘以 $e^{-iq}$ 后，左边的微分误差就是乘积的导数模长。原点的 $q(0)=1351/1024$，用指数级数在这一点估值，无须逐点计算正弦和余弦。

记 $S=-i\sin(x)P$。小参数的指数余项给出

$$
 \left|F(a)-\left(\langle P\rangle+a\langle S\rangle\right)\right|\le10^{-6}.
$$

这里的实部估计已足够。所需的两个平均值仅用 $P$ 的第 $0,1,-1$ 项。程序用整数验证 $|\operatorname{Re}\langle P\rangle|\le10^{-6}$，$\operatorname{Re}\langle S\rangle\le-2/5$。因而 $F(-10^{-5})>0$ 且 $F(10^{-5})<0$。再对 $e^{iq_a}-aS$ 关于 $a$ 求导可得导数的模长不超过 $10^{-4}$。同一小区间上，

$$
 \big|F(a)-F(b)-(a-b)\langle S\rangle\big|\le10^{-4}|a-b|.
$$

由于 $|\langle S\rangle|\ge2/5$，两个根必相等。这给出一个没有任何浮点选择歧义的初值。

[原点](../../../Migration/SeedOrigin.lean) · [微分误差](../../../Migration/SeedTangent.lean) · [三个系数](../../../Migration/SeedMoments.lean) · [介值定理](../../../Migration/SeedMean.lean) · [割线估计](../../../Migration/SeedSecant.lean)

## 一个平方控制所有初始点

令 $B$ 是最高绝对频率为 $224$ 的复三角多项式，定义 $H=3/125-|B|^2$。选取它使

$$
 \|H'-\operatorname{Re}P\|_\infty\le10^{-4}.
$$

这个式子只含有限多项式的乘法、求导和系数求和。其作用是同时给出 $H$ 的全局上界和斜率。取

$$
 \gamma(x)=i(7/32-8H(0))+8\int_0^x e^{i\phi(u)}\,du .
$$

它与坐标复算中的初始曲线至多相差平移。此处以明确定义的锚点固定平移。记 $y=\operatorname{Im}\gamma$，则 $y'=-8\cos q_a$。由 $\|\cos q_a-\operatorname{Re}P\|_\infty\le10^{-4}$ 得到 $|(y+8H)'|\le16/10^4$。一圈长度参数小于 $7$，故

$$
 y(x)\ge \frac7{32}-8\frac3{125}-7\frac{16}{10^4}>\frac1{100}.
$$

[平方证书](../../../Migration/SeedUpper.lean) · [所有点的高度](../../../Migration/SeedInitial.lean)

## 如何复核

[证书生成脚本](seed_witness.py)和[原始整数数据](direct_example.py)给出找出 $P,B$ 的方法。$B$ 由正函数的对数取单边频谱后再指数化得到。该步骤允许使用普通浮点运算。生成之后，每个系数是确定的整数除以二次幂。不同数值库的末位舍入可能不同，仓库固定了核验使用的全部整数。

[整数恒等式](../../../Migration/SeedIntegers.lean)在清除分母后采用 $2^{192}$ 作为进位基数。Lean 逐项证明误差系数严格小于该基数，再验证打包值为零，因而每个误差系数都为零。微分误差和高度误差各自的剩余项用系数绝对值之和控制。上述验证不依赖 Python 的输出正确，也不需要信任浮点运算。

## 仍待完成

[Seed.launch](../../../Migration/SeedGlobal.lean) 给出不依赖参考路径的全时解。证明允许切向速度。[Root.crossing](../../../Migration/SeedFinal.lean) 另需一条满足 [MirrorPath](../../../Migration/DirectTests.lean) 和 Arrives 的参考路径，初始角、半径、锚点都要与上面的初值相同。此时闭合换参恰为恒等映射，结论直接给出同一初始参数的真实弹性流在某一正时刻的每一点都低于 $-1/1000$。这些时空路径条件和终点条件目前尚未全部核验。
