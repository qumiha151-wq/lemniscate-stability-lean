# 第 10.3 节的双向换基估计

[`two_way` 和 `Transfer.banach`](../../Migration/Carrier/Frequency/TwoWay.lean) 给出带任意非负整数次幂权重的双向绝对和估计。可以直接取复 Banach 空间值系数，包括时间连续函数和时间 $L^1$ 函数。

设 $u_{in}$ 是第 $i$ 个向量在频率 $n$ 处的系数模，$\mu_i$ 为对应实数，$|\xi|\le 1$。要求每个向量的模平方和为一，且每个频率满足贝塞尔不等式。再要求有非负的公共序列 $K$，所有多项式加权和有限，且对 $r_n=|n+\xi|$ 有

$$
|r_n^4-\mu_i|u_{in}\le(1+r_n)^2\sum_l K_l u_{i,n-l}.
$$

取 $d_{in}=1+|r_n-|\mu_i|^{1/4}|$，$w_n=1+|n|$，$q_i=1+|\mu_i|^{1/4}$。结论为

$$
\sum_n w_n^k u_{in}\le C_k q_i^k,\qquad
\sum_i q_i^k u_{im}\le 2C_k w_m^k .
$$

常数只用 $K$ 和 $k$。这里的 $q_i$ 与文稿的 $(1+|\mu_i|)^{1/4}$ 等价，两者都介于 $\max(1,|\mu_i|^{1/4})$ 和它的两倍之间。

## 证明的关键

1. [四次项的分离](../../Migration/Carrier/Frequency/FourthGap.lean)对负特征值也成立。结合 $d_{in}\le w_l d_{i,n-l}$，每次[迭代](../../Migration/Carrier/Frequency/LocalizationGain.lean)都多得到两次幂的衰减。于是 $d_{in}^j u_{in}$ 对任意自然数 $j$ 一致有界。
2. [正向求和](../../Migration/Carrier/Frequency/ForwardColumn.lean)只要在两个相反的频率附近求和，余项由平移后的平方倒数级数控制。
3. 反向先插入 $1=\sum_n u_{in}^2$。在 $m,n$ 中选离谱半径更远的频率，把它的一个系数用于衰减。由 $2ab\le a^2+b^2$，[每一项](../../Migration/Carrier/Frequency/ReverseEntry.lean)可用常数乘下式控制

$$
w_m^k(1+||n|-|m||)^{-2}(u_{im}^2+u_{in}^2).
$$

对任意有限指标集求和，[贝塞尔不等式](../../Migration/Carrier/Frequency/BesselRows.lean)直接控制最后两个平方项。这样省去了特征值排序、重数计数以及把高次算子移到测试函数上的步骤。

这组定理只使用上述矩阵条件，不要求给定系统完备。具体算子的矩阵条件、完备性和式 (10.8) 的时间估计需要另证。

## 接续证明

[准周期方程的傅里叶矩阵](../CellMatrix/README.zh.md)从四阶方程推得上文所需的逐向量界。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Frequency.TwoWayAudit`。本组 12 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 12 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Frequency/TwoWayAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Frequency` 中 118 个声明，其中 75 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
