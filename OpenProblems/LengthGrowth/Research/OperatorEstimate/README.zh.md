# 截断前后线性化算子的比较

[`Cut.spatial_estimates`](../../LengthGrowth/TwoEnds/IntervalOperator.lean) 同时处理两个差。$U$ 是原轮廓，$K_A$ 是长度为 $A$ 的截断轮廓，$T$ 是整线算子在向外坐标下相对远场算子的低阶部分。

| 比较对象 | 差的低阶表达式 | 用途 |
|---|---|---|
| 整线算子 | $D\mathcal B(K_A)-D\mathcal B(U)$ | [式 (3)](../RotatingFront/AllTurning.md) 中的算子估计 |
| 拼接参考算子 | $D\mathcal B(K_A)-A_\infty-\chi_A T$ | 修正[参考右逆](../PairedInverse/README.zh.md) |

对每个 $A\ge1$，两种差在区间内各由一个从 $(L^2)^3$ 到 $L^2$ 的有界线性算子给出，范数至多 $C e^{-A/256}$。三个输入是零、一、二阶空间分量。这里用半直线空间表示区间数据，等式只要求在 $0<x<A$ 内几乎处处成立。

[`Represents.row_eq`](../../LengthGrowth/TwoEnds/ClassicalRows.lean) 和 [`linearized_estimate`](../../LengthGrowth/TwoEnds/IntervalOperator.lean) 核对了由函数给出的三个分量和原点迹。第一种差逐点对应带原点项的线性化，最高阶导数及远场漂移在作差时抵消。

## 一个固定积分算子

写 $p=K_A'$，$q=K_A''+K_A^3$，以 $p_0,q_0$ 表示原轮廓的相应量。用 $c=1$ 或 $c=\chi_A$ 表示两种比较。[积分核作差](../../LengthGrowth/TwoEnds/IntegralCoefficients.lean)只需下列恒等式

$$
p\int_0^x qv-cp_0\int_0^x q_0v
=(p-cp_0)\int_0^x qv+cp_0\int_0^x(q-q_0)v.
$$

[固定算子](../../LengthGrowth/TwoEnds/WeightedRow.lean) $v\mapsto e^{-x/256}\int_0^x v$ 在半直线 $L^2$ 上有界。把逆权重移到积分外的系数上，两项中各有一个指数小的因子。[原点迹](../../LengthGrowth/TwoEnds/SpatialFamilies.lean)用同一权重处理。[四维状态比较](../SignedEstimate/README.zh.md)统一控制其余系数。

[`change_small`](../../LengthGrowth/TwoEnds/RowDifference.lean) 和 [`uncut_small`](../../LengthGrowth/TwoEnds/UncutDifference.lean) 还证明了长度连续变化时可以选取强连续的算子族。[时间上的求逆](../PhysicalInverse/README.zh.md)将这条估计应用于实际的双端方程。另见[有符号区间上的积分不等式](../SignedComparison/README.zh.md)。

## 复核

在 [LengthGrowth](../../) 运行 `lake build LengthGrowth.TwoEnds.OperatorEstimateAudit`。本组 17 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 895 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/TwoEnds/OperatorEstimateAudit.lean)覆盖本次导入的 `LengthGrowth.TwoEnds` 中 1334 个声明，其中 988 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
