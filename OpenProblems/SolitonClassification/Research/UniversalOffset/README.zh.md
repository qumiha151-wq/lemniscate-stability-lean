# 与出发截面无关的负横向系数

[`inlet_exists`、`Far.full_limit`、`Inlet.negative` 及 `Inlet.agree`](../../SolitonClassification/Spiral/UniversalOffset.lean) · [旋转解的分步证明](../RotatingFamily/README.zh.md)

任取上一节[出发弧](../OutgoingDiameter/README.zh.md)的序列，满足 `R→∞` 和 `bR²→B`。在放大坐标 `s=R³+t/R` 下考察

$$ (k/R,v/R^2,-F/R^3,G/R^3). $$

在每个有限的 `t` 处，即使同时让放大时间随序列趋近 `t`，上述四元组也收敛到一条唯一轨迹。这里的收敛对整列成立。

## 确定极限

1. [精确缩放](../../SolitonClassification/Spiral/FastDeparture.lean) 把两个驱动系数变为 `1/R⁴,b/R⁴`。由出发截面数据的有界性得到收敛子列，极限解在整条实轴上存在。
2. [负时间端](../../SolitonClassification/Spiral/IncomingOrbit.lean) 上，极限状态 `(K,V,−f,g)` 到 `(0,0,0,1)` 的最大坐标距离至多为 `15q exp(t/4)`。极限方程给出 `f²+g²=1`。
3. [唯一性](../../SolitonClassification/Spiral/InletSeparation.lean) 直接比较两条入射解。取 `K,V,f` 的三个差，令 `u` 为其和，`Z` 为两两之差的平方和。约束给出 `|Δg|≤|Δf|`，代入微分方程可得

$$ (u^2-3Z)'\ge u^2+Z. $$

   比较量在负无穷远处为零，所以 `3Z≤u²`。当两条解在截面上的 `K+V+f` 相等时，四个坐标都相等。与平衡解比较还给出 `K,V,f` 在入射半轴上的严格正性。

4. [符号与截面无关性](../../SolitonClassification/Spiral/UniversalOffset.lean) 构造实值切线角，验证[已有解析比较定理](../../SolitonClassification/IncomingSign.lean)的全部条件。因此以

$$ A_f=\sqrt{K^4/4+V^2},\qquad B_f=-(K^2/2)f-Vg $$

   定义的极限 `C_f=lim B_f/√A_f` 存在，且 `C_f≤−1/100`。更换任何允许的小截面只会平移极限轨迹，`C_f` 的值不变。

这里的负号描述放大后的出发极限。把它传递到实际回返段的末端还需要估计长时间累积误差。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Spiral.UniversalOffsetAudit`。本组 5 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1486 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Spiral/UniversalOffsetAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Spiral` 中 583 个声明，其中 430 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
