# 回程的局部紧性

[`Run.compact`](../../SolitonClassification/Ray/DepartureData.lean) 适用于尚未闭合的射击轨道。只要初值盒与换向宽度固定，且 $R\to\infty$，就能同时提取位置和应力的局部一致收敛子列。

在[物理弧长](../../SolitonClassification/Ray/ReturnMotion.lean) $s=R^3(1+t)$ 处记 $Y(t)=X(s)/R^3$，$W(t)=S(s)/R^6$。[`Run.motion`](../../SolitonClassification/Ray/RunEquations.lean) 验证了平均方程需要的原始微分方程，快参数为 $R^6$。

## 只用起点数据

以前的全局紧性论证需要整条曲线上的界。这里由[去程末端估计](../../SolitonClassification/Ray/RunStart.lean)得到 $|Y(0)|,|W(0)|\le2$，由单位速度和 $|W'|\le |Y|$ 得到[多项式增长界](../../SolitonClassification/Ray/GrowthBounds.lean)

$$
|Y(t)|\le2+|t|,\qquad |W(t)|\le2+(2+|t|)|t|.
$$

对 $(Y,W)$ [同时乘以 $1/(1+t^2)$](../../SolitonClassification/Ray/TemperedPair.lean)，得到[一致有界且 Lipschitz 的函数族](../../SolitonClassification/Ray/WeightedBounds.lean)。[`origin_compact`](../../SolitonClassification/Ray/OpenCompactness.lean) 提取子列后在各个紧区间上乘回权重。

结合[换向下界](../Transition/README.zh.md)，任意这类极限都满足 $|Y(0)|=1$、$W(0)=0$，且存在 $b>0$ 使得 $0<t\le b$ 上 $|W(t)|>0$。因此可以在右侧直接使用已有的[平均方程](../../SolitonClassification/Limits/EffectiveSystem.lean)。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Ray.OpenLimitsAudit`。本组 9 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 324 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Ray/OpenLimitsAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Ray` 中 809 个声明，其中 550 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
