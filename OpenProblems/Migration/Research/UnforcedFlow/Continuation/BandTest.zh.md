# 一次核验同时控制误差和它的空间导数

把一段轨迹的归一化时间参数记为 $\sigma$，把 $1-2\sigma$ 写成 $\cos t$。考虑含有空间和时间两个方向的有限多项式

$$
E(t,x)=\sum_{i,j}c_{ij} e^{\,i_{\rm c}(2i-k)x}e^{\,i_{\rm c}(j-m)t},\qquad 0\le i\le k,
$$

其中 $i_{\rm c}$ 是虚数单位。如果 $C$ 是所有系数的实部、虚部绝对值之和，那么

$$
|E|\le C,\qquad |\partial_x E|\le k C.
$$

第二个界只需对有限项求导。它不需要另一次乘法，也不需要估计任何二阶导数。

## 在压缩存储下求导

整数多项式把位置 $i,j$ 放在下标 $n=i+Wj$。由 $k<W$，读出时 $i=n\bmod W$。[读出映射](../../../Migration/BandTestRead.lean)使用频率 $2\min(n\bmod W,k)-k$。这个截断在所有有效的位置上都不改变数值，同时可为每个下标无条件地证明频率绝对值不超过 $k$。[逐项求导](../../../Migration/BandTestDerivative.lean)因此只需使用已计算的系数总量。

## 应用到角度方程

对 $J=q_x^2-B$，空间带宽为 $4n+2$，其中 $n+1$ 是角度正频率的个数。[Band.slope](../../../Migration/BandTestRate.lean)给出 $|2q_xq_{xx}-B_x|\le (4n+2)C$。这里只要检查 $J,H,Z$ 三项。以前的单独求导检验仍然可用。

[复乘法](../../../Migration/BandTestProducts.lean)用两次整数乘法计算复数的平方，用三次整数乘法计算两个不同复数的乘积。[汇总定理](../../../Migration/BandTestFinal.lean)严格证明三项检验足以推出所需的四个不等式。

独立整数程序对全部 454 段使用上述导数界后，角度方程耗用的误差预算最多约为 3.302%。这个比例来自实际数据的外部计算，Lean 的一般定理不依赖于它。
