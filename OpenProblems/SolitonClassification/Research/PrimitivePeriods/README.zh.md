# 最短周期、互素性与旋转群

[`primitive_periods`](../../SolitonClassification/Cycles/PrimitivePeriods.lean) 适用于固定绝对绕数 $N>0$、最小相对应力至少为固定 $\delta>0$、峰值应力充分大的原始闭合轮廓。它**不要求镜面对称**。原始指按最短几何周期计数。

所有曲率零点都是简单拐点。其个数为 $2M$，其中 $M>0$ 且 $\gcd(N,M)=1$。旋转群的阶数等于最短支撑周期在几何周期中的重复次数。

| 轮廓 | 旋转群阶数 | 每个最短支撑周期的整波数 | 该周期的绝对转角 |
| --- | --- | --- | --- |
| 短周期 | $M$ | 1 | $2\pi N/M$ |
| 非短周期，$M$ 为奇数 | 1 | $M$ | $2\pi N$ |
| 非短周期，$M$ 为偶数 | 2 | $M/2$ | $\pi N$ |

## 为什么重复次数只能取这些值

对非短周期解，[`exact_index`](../../SolitonClassification/Cycles/IndexFormula.lean) 先证明重复次数等于 $\gcd(2N,M)$，此时还不需要最短几何周期假设。

* [公因子返回定理](../AllDivisors/README.zh.md)说明每个公因子都给出一个支撑周期，故最大公因子整除重复次数。
* 反方向利用[转角误差估计](../../SolitonClassification/Cycles/TurnDivisibility.lean)。重复次数有上界，因此单次转角与整数倍 $\pi$ 足够接近时便严格相等。支撑重复次数同时整除 $2N$ 和 $M$。
* [原始性](../../SolitonClassification/Cycles/PrimitiveIndex.lean)排除重复次数与 $N$ 有公共因子。[最短支撑周期定理](../../SolitonClassification/Cycles/UnitSupport.lean)随即给出表中的奇偶分类。

## 与镜面对称计数共用一个门槛

取 $0<\delta<a_*^2$。[`shape_number`](../../SolitonClassification/Cycles/ShapeNumber.lean) 将以上结果和[三种镜面对称形状](../ThreeShapes/README.zh.md)合并。超过统一门槛后，若 $N,M$ 不互素，原始轮廓不存在。对充分大的 $M$，满足条件的镜面对称图像相似类数量在互素时是 3，其余是 0。这个计数没有排除附加的无镜面对称解。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Cycles.PrimitivePeriodsAudit`。本组 11 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1407 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Cycles/PrimitivePeriodsAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Selected.Family.Cycles` 中 222 个声明，其中 168 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
