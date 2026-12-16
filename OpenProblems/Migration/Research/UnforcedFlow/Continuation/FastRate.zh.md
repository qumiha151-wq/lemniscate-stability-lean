# 同奇偶性的时间导数只累加一次

令 $Y=e^{it}$。对 $j\ge1$ 写

$$
D_j(Y)=Y^{j-1}+Y^{j-3}+\cdots+Y^{1-j},\quad D_0=0.
$$

切比雪夫多项式的导数等于 $jD_j$。它满足

$$
D_{j+2}=D_j+Y^{j+1}+Y^{-j-1}.
$$

因此求 $\sum_j a_j D_j$ 时，只需从高频向低频依次扫描，分别记录偶数项与奇数项的后缀和。遇到 $j+2$ 时，同一奇偶性上已积累的系数乘 $Y^{j+1}+Y^{-j-1}$ 记到输出中，剩下的部分留给 $D_j$。扫完时 $D_0=0$、$D_1=1$。去掉端点仿射插值所产生的常数另加一次。

[递推恒等式](../../../Migration/FastRateScalar.lean)和[扫描不变量](../../../Migration/FastRateSweep.lean)证明每个实部和虚部都与原展开相等。[系数上界](../../../Migration/FastRateBounds.lean)也保持不变。[最后的推论](../../../Migration/FastRateFinal.lean)直接使用原有误差检验。
