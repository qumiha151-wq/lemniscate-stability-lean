# 第一段比较的精确演化

[`first_comparison`](../../Migration/Carrier/Corrector/FirstComparison.lean) 从满足慢方程的正则简单相位出发，选择离开分支和充分小的指定投影，得到同一族有初始嵌入性与长度极限的真实轨道。假设相应单周期末态有光滑正则的向前解 $Z$，则任取固定有限时间 $S\ge0$，存在 $C,H\ge0$ 和 $\eta>0$。对充分大的 $N$，每个 $|\kappa|\le\eta$ 都有从该轨道真实末态出发的运动。

令 $R_N$ 是[精确对齐的参考运动](../ComparisonInput/README.zh.md)，$Y_N$ 是本段解。结论包括

$$
Y_N(0)=X_N(0),\qquad
\sup_{0\le t\le S}\|Y_N(t)-R_N(t)\|_{C^{10}}
  \le C/N+H|\kappa|.
$$

这里空间范数取零到十阶导数上确界的最大值。曲线闭合且正则，时间内部逐点满足

$$
(Y_N)_t\cdot N=-F(Y_N)+\kappa k.
$$

取 $\kappa=0$ 就得到自由流的第一段比较。一般 $\kappa$ 的结论只涉及新时间段，之前的长轨道按自由流构造。

## 证明如何接续

* [`measured_bound`、`measured_errors`](../../Migration/Carrier/Corrector/FirstComparison.lean) 证明输入与斜率倒数一致有界，向量误差和主系数差共用 $C_0/N$ 上界。先取时间段，再确定充分大的周期。
* [`Correction.normal`](../../Migration/Carrier/Corrector/PhysicalDynamics.lean) 把[非线性修正](../UniformCorrection/README.zh.md)还原为曲线上的空间和时间导数。长度项投影等于带符号曲率乘惩罚系数。
* [`Compared`](../../Migration/Carrier/Corrector/ComparedMotion.lean) 同时保留初值、闭合性、正则性、法向方程和傅里叶估计。由四个空间导数的六阶傅里叶控制得到十阶空间界。

这里的接续指位置在共同时间切片逐点相等。单周期向前解的构造、跨接点的光滑重参数化及宏观第二段比较仍需另证。

## 接续证明

[由时间积分控制整个时间段](../StrongInverse/README.zh.md)同时控制变系数方程的解及其高阶导数的时间积分。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Corrector.FirstComparisonAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 785 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Corrector/FirstComparisonAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Corrector` 中 280 个声明，其中 173 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
