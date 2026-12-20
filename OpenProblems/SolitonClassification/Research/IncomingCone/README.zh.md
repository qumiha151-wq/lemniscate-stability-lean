# 折返点处的唯一进入轨道

[`unique_tip`](../../SolitonClassification/Transverse/TipConvergence.lean) 给出固定小参数 $0<q\le 10^{-13}$ 时的唯一极限状态。每个[折返点状态](../InnerLaunches/README.zh.md)收敛子列都满足同一条件，因此原序列整体收敛。

## 比较两条轨道

在负时间半轴上，记两条轨道的三个小坐标 $K,V,-p$ 的差为 $a,b,c$。令

$$E=a^2+b^2+c^2,\qquad H=2(a+b+c)^2-5E.$$

[`Cone.increase`](../../SolitonClassification/Transverse/ConeDifference.lean) 控制三次项和单位圆约束带来的误差，给出 $H'\ge E$。若某处 $H<0$，则在它之前 $H'$ 有严格正的统一下界。这与 $H$ 在整个负时间半轴上有下界矛盾。因此 [$H\ge0$](../../SolitonClassification/Transverse/PastSeparation.lean)。

两状态若有相同坐标和，就必有 $E=0$。与直线解比较还给出三个坐标的[严格正号](../../SolitonClassification/Transverse/PositivePast.lean)和[向过去的指数衰减](../../SolitonClassification/Transverse/PastDecay.lean)。

## 符号定理的应用

[实值角度](../../SolitonClassification/Transverse/FrozenAngle.lean)从初始反正弦值开始积分，满足正余弦关系且向过去趋于零。[`LaunchData.incoming`](../../SolitonClassification/Transverse/PositiveDeparture.lean)由此验证了[解析符号定理](../../SolitonClassification/IncomingSign.lean)要求的全部条件，得到 $C_{\rm f}\le-1/100$。

## 接续证明

[横向常数与位置](../SignedTransverse/README.zh.md)给出与截面选择无关的一致极限。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Transverse.IncomingConeAudit`。本组 13 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1405 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Transverse/IncomingConeAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Ray` 中 1793 个声明，其中 1323 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
