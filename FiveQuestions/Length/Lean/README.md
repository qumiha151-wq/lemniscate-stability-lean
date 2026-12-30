# 转角与耗散

[正文](../Angular.zh.md) · [Lean 源码](AngularBarrier.lean) · [公理输出](verification.json)

模块用 Lean 4.33.1 和固定 mathlib 缓存直接编译。AngularBarrier 中的七个定理只用标准公理。在有相应依赖的环境中也可以在本目录运行 `lake build`。

- `sign_identity`、`good_sign` 和 `other_sign` 验证端点斜率取不同符号时的二次式估计。
- `polynomial` 用两个有理系数恒等式证明，正文第 2 节的八次多项式在整个 $[1/2,\infty)$ 上为正。
- `height`、`block` 和 `absorb` 把任意有限块的振荡估计与势能下界转化为高度控制，再分出 $b^{3/2}$ 项。

起点是实数和有限集。曲线微分、弧段积分、微分方程的定量连续依赖和图的构造仍由正文证明。

## 过零时的应力

[应力判据](../Stress.zh.md)的[第二个模块](StressCap.lean)有七个定理。`small_height`、`speed`、`crossing` 从局部应力上界导出点态下界。`payment`、`join` 用精确有理数支付两端的斜率项。`count` 和 `product_rate` 给出计数与下降估计的代数部分。每条声明的公理依赖见同一核验记录。

## 高频相位

[第三个模块](ZeroPhase.lean)新增九个定理，编译与公理输出在上面的核验记录中。

- [允许应力为零的相位证明](../ZeroStress.zh.md)用到的径向与角向抵消、乘子截断后的符号，分别见 `radial`、`angular`、`capped_branch`。
- [压缩引理](../Compression.zh.md)中接触集合与开区间的导数费用见 `contact`、`tent`。
- [只用长度上界的证明](../HighFrequency.zh.md)中，`saturation` 比较三个变分项，`bending_decay` 从积分不等式推出弯曲能界。`peak_alternative` 说明截断误差不消失会迫使出现最大量级的尖峰。`time_pair` 控制时间导数中的乘积项。

这个模块核验上述实数不等式。测度的紧性、沿路径运输、振子平均与方向测试的空间估计仍为解析证明。

## 从初始长度估计能量下降

[第四个模块](Bending.lean)有九条定理。它使用 Lean 的 module 格式直接编译。

- `initial_record` 对应[改进的多尺度初值估计](../Torus.zh.md)。`tangent_energy`、`profile_cost`、`change_space` 核验[一维常数](../Bending.zh.md)中切线比较、等号代价和换元的标量步骤。
- `loss` 代入相位上界，`clock_bound` 则在绝对连续函数上从几乎处处的不等式证明连续时间比较，允许物理时间停滞。输入包括正弯曲能及其负四次幂的绝对连续性。
- `relative_time`、`half_time`、`half_margin` 将能量比较换回相对时间。最后一条允许 1/2000 的绝对误差。振子平均常数的有理界由[整数程序](../oscillator.py)单独检查。

一维变分问题的存在性、正极小点的排除、极限应力的提取和由子列极限得到对所有初值的一致性仍由正文证明。
