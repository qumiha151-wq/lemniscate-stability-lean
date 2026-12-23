# 式（4.9）远离转弯处的三个估计

[`LocalOdd.at_scale`](../../Migration/Carrier/SpatialDifference/LocalizedOddFields.lean) 补齐[全局估计](../OddFields/README.zh.md)以外的最后一行。选式（4.8）的光滑频带，$N\ge16$、$0\le\kappa\le10^{-4}$、$K\ge1$ 且 $J\ge K+1$。设 $G$ 是有界连续函数，在其非零处 $|\sin q|\ge\delta>0$。则
$$
 (u-d_\infty\sin q)G,\quad
 (Z-d_\infty\cos q)G,\quad
 (Z'+d_\infty\sin q)G
$$
乘上任意允许的指数权 $e^{-\alpha t}$ 后，三者的时间傅里叶密度都满足
$$
 |\widehat F(\xi,q)|\le C_{J,K}\frac{\|G\|_\infty}{\delta^2}\frac{D_*}{m}E_K(\xi).
$$
其中 $D_*/m\le e$ 且 $e\le d_\infty\le5e$。因此加入单独保存的时间常数后，三个场在该区域均具有原稿要求的 $O(e)$ 控制。

## 频率端的抵消

[`LocalOdd.sharp`](../../Migration/Carrier/SpatialDifference/OddBandCancellation.lean) 同时处理空间阶数 $a=0,1,2$。每个频率乘上 $x^a$、截断和热乘子后，用[差分法则](../HeatSymbolDifferences/README.zh.md)取两次相邻差分，得到 $x^{a-2}\le1$。全频带求和只消耗一个 $m$，再由 $L_m\ge m^2/4$ 得到 $D_*/m$。低频边界项由[分部求和公式](../AngularSummation/README.zh.md)显式保留。

这个证明还适用于满足 $|G(q)|\le B\sin^2 q$ 的连续因子，允许其支撑碰到转弯处。

## 接续证明

[偶热解的初值重建](../EvenReconstruction/README.zh.md)验证余弦系数的绝对可和性、任意次频率矩以及每个角度上的反演。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.SpatialDifference.LocalizedOddFieldsAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 24 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/SpatialDifference/LocalizedOddFieldsAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.SpatialDifference` 中 195 个声明，其中 162 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
