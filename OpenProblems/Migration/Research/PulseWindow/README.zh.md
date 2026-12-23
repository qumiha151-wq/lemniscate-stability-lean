# 连续函数空间中的式（4.12）

[`on_window`](../../Migration/Carrier/TimeFourier/PulseWindow.lean) 验证整个角区间 $Q=[-\pi/2,\pi/2]$ 上的傅里叶估计。令 $K\ge1$、$n\ge2$、$|\lambda|\le\varepsilon/2$、$0\le\alpha\le1/2$。每个场都有一个连续的 $C(Q,\mathbb C)$ 值密度 $U$，在这个空间内绝对可积，满足
$$
 \|U(\xi)\|_\infty\le C_K |\lambda| v(n)\mu(\xi)^\ell E_K(\xi).
$$
各场的 $\ell,v$ 见[逐点估计表](../PulseSpectrum/README.zh.md)。特别地，$E_p$ 的一阶界和 $P_p$ 的零阶界同为 $C_K|\lambda|/n^2$。原稿允许的对数损失在这一步可以省去。

## 从逐点估计到函数值积分

1. `height_smooth` 化简高度误差，得到每个时间切片的空间光滑性。`mass_integral_cont` 用可积的时间指数函数一致控制积分核，得到积分质量误差的空间连续性。支撑外两项都局部恒为零。
2. `as_window` 将角度和频率的联合连续性写成从实频率轴到 $C(Q,\mathbb C)$ 的连续映射。`arc_integrable` 用同一个零阶包络验证绝对可积性，使用一阶估计的场也满足这一步。
3. `synthesis_apply` 证明 Bochner 积分与逐点求值可交换。对所有 $t\le0$ 和 $q\in Q$，`OnWindow` 要求的等式为
$$
 \left(\frac1{2\pi}\int_{\mathbb R}e^{it\xi} U(\xi)\,d\xi\right)(q)
 =e^{-\alpha t} f(t,q).
$$

本结论处理快波列及两个误差。慢热方程背景与含变厚度系数的修正方程另需证明。

## 接续证明

[奇对称热解怎样保持两条分支分开](../OddHeat/README.zh.md)处理慢背景中的奇对称分量，给出完整的时间方程与两端斜率。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.TimeFourier.PulseWindowAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 74 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/TimeFourier/PulseWindowAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.TimeFourier` 中 191 个声明，其中 141 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
