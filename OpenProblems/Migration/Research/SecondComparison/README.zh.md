# 第二段比较的精确演化

[`second_comparison`](../../Migration/Carrier/Macroscopic/SecondComparison.lean) 处理带有初始位移的闭曲线。给定 $2\pi$ 周期的光滑正则参考运动 $X$，它在 $[0,S]$ 上满足自由弹性流的法向方程，光滑性和正则性延续到某个 $S+\delta$。

对每个 $\varepsilon>0$，存在两个正数 $A,\eta$。只要初始曲线 $\varphi$ 满足

$$
 A_1(\varphi-X(0))\le A,\qquad A_5(\varphi-X(0))<\infty,
$$

则对所有 $|\kappa|\le\eta$，都有一条从 $\varphi$ 精确出发的闭曲线运动 $Y$。其中 $A_j$ 是带权 $(1+|m|)^j$ 的傅里叶绝对和。阈值与初始五阶范数的大小无关。

## 几何结论

[`NearMotion` 和 `deformed_motion`](../../Migration/Carrier/Macroscopic/NearbyEvolution.lean) 给出每一时刻的五阶空间正则性和处处非零的速度。在开时间区间上有

$$
 V_{\rm n}=-F+\kappa k.
$$

`NearMotion.distance` 在整个闭时间区间控制位置和一阶导数的误差，界均为 $\varepsilon$。尤其是，曲线的整体平移计入误差。

## 参考运动如何进入估计

[`reference_parameters`](../../Migration/Carrier/Macroscopic/SecondComparison.lean) 用平滑截断延拓时间变量，保留 $[0,S]$ 内的原系数。由正则性直接得到四阶主项的正性、其解算子的界以及切向速度的界。`Benchmark.exact` 利用法向方程消去自由流残差。新增惩罚项的代价至多是 $K^3|\kappa|$，因此能使用[非零初值稳定性](../LowTraceStability/README.zh.md)。

这一步给出了扰动后的真实运动。它以给定的光滑自由流为前提，尚未证明各段在接缝处光滑。

## 接续证明

[同一条初始曲线上的严格分离](../CommonUnits/README.zh.md)把第一段末态作为第二段初值，换算时间与惩罚系数并保留严格几何余量。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Macroscopic.SecondComparisonAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 806 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Macroscopic/SecondComparisonAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Macroscopic` 中 109 个声明，其中 75 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
