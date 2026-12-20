# 穿过小应力区间的统一误差

沿用[修正公式](../CorrectedFields/README.zh.md)中的 $Q,J,r$。设 $D$ 为[直径长度尺度](../TripLimits/README.zh.md)，$\delta=D^{-2/3}$，慢时间 $t$ 从去程折返点起算。Lean 使用 $D=R^3$。在射击参数固定后，以下常数与曲线序号和取样时间无关。

## 折返点也在区间内

[`uniform_cost`](../../SolitonClassification/Transverse/DefectEstimate.lean) 用同一个常数控制两个原函数及其余项的分子。[`Series.floors`](../../SolitonClassification/Transverse/ReturnFloor.lean) 将折返点附近的线性增长和稍后的抛物线极限合并。对充分靠后的曲线，在 $0\le t\le 3/(2\gamma)$ 上有 $r(t)^2\ge a(\delta^2+t)$，其中 $a>0$。

[积分比较](../../SolitonClassification/Transverse/SingularTravel.lean)只要求势函数在所考察的区间内可微。用 $(\delta^2+t)^{-1/2}$ 与 $(\delta^2+t)^{-1}$ 分别控制两个积分，再去掉修正项。

## 结论

[`Trip.tensor_error`](../../SolitonClassification/Transverse/TransverseControl.lean) 给出整个区间上 $|Q(t)-Q(s)|\le C\delta^2$。换用内层时间 $x=s/\delta^2$，[`Trip.matching`](../../SolitonClassification/Transverse/TransverseControl.lean) 给出

$$\frac{|J(t)-J(\delta^2x)|}{\delta}\le\frac{C'}{1+x},\qquad 0\le\delta^2x\le t\le\frac{3}{2\gamma}.$$

先固定 $x$ 再令 $D$ 增长，最后让 $x$ 增长即可消去这段误差。

## 接续证明

[横向位置公式](../TransversePath/README.zh.md)将两条估计应用于原曲线。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Transverse.IntegratedFieldsAudit`。本组 11 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1353 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Transverse/IntegratedFieldsAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Ray` 中 1537 个声明，其中 1102 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
