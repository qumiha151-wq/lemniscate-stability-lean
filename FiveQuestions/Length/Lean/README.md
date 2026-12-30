# 转角与耗散

[正文](../Angular.zh.md) · [Lean 源码](AngularBarrier.lean) · [公理输出](verification.json)

模块用 Lean 4.33.1 和固定 mathlib 缓存直接编译。AngularBarrier 中的七个定理只用标准公理。在有相应依赖的环境中也可以在本目录运行 `lake build`。

- `sign_identity`、`good_sign` 和 `other_sign` 验证端点斜率取不同符号时的二次式估计。
- `polynomial` 用两个有理系数恒等式证明，正文第 2 节的八次多项式在整个 $[1/2,\infty)$ 上为正。
- `height`、`block` 和 `absorb` 把任意有限块的振荡估计与势能下界转化为高度控制，再分出 $b^{3/2}$ 项。

起点是实数和有限集。曲线微分、弧段积分、微分方程的定量连续依赖和图的构造仍由正文证明。

## 过零时的应力

[应力判据](../Stress.zh.md)的[第二个模块](StressCap.lean)有七个定理。`small_height`、`speed`、`crossing` 从局部应力上界导出点态下界。`payment`、`join` 用精确有理数支付两端的斜率项。`count` 和 `product_rate` 给出计数与下降估计的代数部分。每条声明的公理依赖见同一核验记录。
