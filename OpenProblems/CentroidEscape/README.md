# 自由弹性闭曲线的质心可以逃向无穷远

按弧长取平均，存在光滑闭浸入解，使质心的横坐标为 $c(1+4t)^{1/4}$，其中 $c>0$。解满足纯法向速度方程，允许自交。

## 三种构造

| 目标 | 方法 | Lean 核验目标 |
|---|---|---|
| [无穷多条转数为一的解](Research/Radial/README.zh.md) | 用半圆面积计算横向平均，得到正的渐近系数和整族解。 | 在 `Research/Radial` 中核验 `RadialCentroid.RadialFlowAudit` |
| [只判定发散](Research/Intrinsic/README.zh.md) | 两个观测点控制质心，半段曲线在整个区间上一次估计。证明 $c>1/60$。 | `CentroidEscape.Intrinsic.AxiomAudit` |
| [高精度系数](Research/Chords/README.zh.md) | 三条各 24 段的近似给出 $0.5048248661035<c<0.5048248661036$。 | `CentroidEscape.ShortAudit` |

若只需一个例子，可以从[十页英文证明](Research/Intrinsic/Intrinsic.tex)的第 2 页和[中文导读](Research/Intrinsic/Guide.zh.tex)开始。两个观测点控制平均位置的不等式对任意弧长参数曲线成立。新的[最终定理](CentroidEscape/Intrinsic/Solution.lean)和[核验记录](Research/Intrinsic/verification.json)不依赖旧版的有限计算。

[更早的核验记录](STATUS.txt) · [自由流的整体迁移问题](../Migration/) · [带长度惩罚的整体迁移问题](../PenalizedMigration/)
