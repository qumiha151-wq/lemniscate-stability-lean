# 整个回返段的直径极限与应力下界

[`Far.pair_uniform`](../../SolitonClassification/Spiral/RotatingDiameter.lean) · [`Far.corridor` 和 `Corridor.lower`](../../SolitonClassification/Spiral/ReturningStress.lean) · [旋转解的分步证明](../RotatingFamily/README.zh.md)

继续取 `R→∞`、`bR²→B`，并保持固定的小出发截面。令 `τ=(s−R³)/R³`，`Y=X/R³`，`W=S/R⁶`。取初始切向为复数 `1`，`γ` 为归一化振子的平均切向速度。整个闭区间 `[0,2/γ]` 上一致地有

$$ Y(\tau)\to 1-\gamma\tau,\qquad
   W(\tau)\to -(2\tau-\gamma\tau^2)/3. $$

此外对每一个固定的 `0<T<2/γ`，存在与序列下标无关的 `D>0`，使所有充分大的下标在 `0≤τ≤T` 上满足

$$ R^{-4}+\tau\le D\,|W(\tau)|. $$

第一个结论包含两个端点。第二个结论只到任意固定的内部终点，在这里可始终定义应力方向。

## 证明顺序

1. [慢时间方程](../../SolitonClassification/Spiral/RotatingMotion.lean) 允许生成元趋于恒等映射，给出整条实轴上的局部紧致性。
2. [由快到慢](../../SolitonClassification/Spiral/DepartureBridge.lean) 把快速时间 `t=R⁴τ` 上的支撑和应力精确换算到慢时间。由负横向系数证明中得到的应力投影增长，实际轨迹最终进入[单侧增长区间](../StressMatching/README.zh.md)。
3. [回返抛物线](../../SolitonClassification/Spiral/RotatingDiameter.lean) 用增长下界排除零应力停留，应用已有的平均方程解，再由子列判据得到整列一致收敛。
4. [全段正下界](../../SolitonClassification/Spiral/ReturningStress.lean) 分别处理有界快速时间、增长区间、远离慢时间零点的闭区间。三段估计给出上述同一个 `D`，可直接代入横向匹配定理。

这些结论适用于所有满足出发条件的序列，尚未要求末端回到中心。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Spiral.ReturningStressAudit`。本组 5 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1494 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Spiral/ReturningStressAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Spiral` 中 959 个声明，其中 725 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
