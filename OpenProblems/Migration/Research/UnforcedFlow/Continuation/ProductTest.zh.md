# 用四个多项式检查角度方程

角度方程看起来含有五次非线性。引入两个辅助多项式后，最高只需计算两个时空多项式的乘积。它们可以任意选取。下述误差界同时验证它们的精度，因此生成近似值的算法不会进入解析证明。

## 四项误差

取长度为 $S$ 的一段，使用归一化时间 $\sigma\in[0,1]$，从 $1$ 向 $0$ 演化。令 $q$ 为未修正的角度加上 $\pi/2$，令 $v=q_x$，$w=q_{xx}$。用 $B$ 逼近 $v^2$，用 $P$ 逼近 $w^2-v^4/2$ 减去平均值后的零均值原函数，用 $M$ 逼近该平均值。需要检查的四个表达式为

$$
\begin{aligned}
J&=v^2-B,\\
J_x&=2vw-B_x,\\
H&=w^2-B^2/2-M-P_x,\\
Z&=q_\sigma+S[-q_{xxxx}+v(P-5B_x/4)].
\end{aligned}
$$

[平方和导数](../../../Migration/ProductTestSquare.lean)、[应力和演化](../../../Migration/ProductTestStress.lean)给出了对应的整数多项式及其恒等式。[Checks](../../../Migration/ProductTestBound.lean) 证明取各自系数绝对值之和即可得到整个连续矩形上的界。$P$ 的零均值条件由每个时间系数的常数项精确核验。

## 只改动一段

为使原始曲线严格闭合，在起始段使用

$$f=q-\pi/2-c\sigma\sin x.$$

其中 $c$ 是真实闭合参数与二进制近似值的差，其绝对值不超过 $\delta=2^{-210}$。其余各段令 $c=\delta=0$。这样，在需要比较高度的 $x=0$ 处，角度值完全不变。第一段另需 $|v|\le512$、$|w|\le2^{20}$、$|P-5B_x/4|\le2^{36}$。各阶正弦导数的绝对值都不超过一，故四个误差界分别加上

$$2^{11}\delta,\quad 2^{22}\delta,\quad 2^{22}\delta,\quad [1+S(1+2^{36})]\delta.$$

[初值修正](../../../Migration/ProductTestShift.lean)和[高度速度](../../../Migration/ProductTestForcing.lean)还给出高度方程中采样速度的修正量 $2^{28}\delta$，条件为 $|q(\sigma,0)|\le3$。[汇总定理](../../../Migration/ProductTestFinal.lean)把四项误差交给前面的原函数估计。

以上结论是对任意输入成立的核验定理。具体 454 段的整数数据和其余标量检验仍需逐段核验。
