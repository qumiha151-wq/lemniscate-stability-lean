# 公共时钟下的位置紧致性

[原稿第 2 节](../LongChords/MacroscopicPhase.md) · [时钟与能量](../PhysicalConvergence/README.zh.md) · [Lean 证明](../../LengthGrowth/LongChords/PositionCompactness.lean)

## 同一条子列

`Material.position_subsequence` 对两个直角坐标分量同时抽取子列。物理时间和能量在 $[0,1]$ 上一致收敛，位置在 $[0,1]\times[0,3]$ 上一致收敛。每个极限分量在空间变量上有同一个 Lipschitz 上界 $C$。三个空间周期给后续向前取平均留出余量。

[`Coordinate`](../../LengthGrowth/LongChords/PositionMotion.lean) 要求每个分量满足弯曲坐标的 Frenet 方程、速度公式和零均值的输运规范。平移由初始时刻标签零处的位置固定。若采用原稿的初始均值归零，只需减去初始曲线的均值，一致收敛保证这些均值也收敛。

## 固定尺度上的估计

[`Frame.gauge` 与 `Frame.flux_top`](../../LengthGrowth/LongChords/PositionAverages.lean) 从输运项的变差估计和零均值得到逐点界，再对速度取两次向前平均。设 $A_h$ 表示宽度为 $h$ 的平均，$X$ 是任一位置分量。取 $\epsilon\le h\le 1/2$，有
$$
 |A_h^2X-X|\le 2hC,\qquad
 |A_h^2X(t,x)-A_h^2X(s,x)|\le B_h |t-s|,
$$
其中 $s,t$ 是时钟变量，$B_h=(4C+3+3/(2h))C(T+M^2)$。这里使用物理时间的导数 $\Delta/(1+d)$ 抵消速度估计中的耗散增长。

当 $|x-y|\le 2h$ 时，`Coordinate.modulus` 给出
$$
 |X(t,x)-X(s,y)|\le 6hC+B_h|t-s|.
$$
先按所需精度选定 $h$，再令序列指标充分大，就得到抽取子列所需的等度连续性。`distance_bound` 通过按两点距离选取尺度，并在远距离时使用周期性，得到极限的空间估计。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.PositionCompactnessAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 217 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/PositionCompactnessAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords` 中 1612 个声明，其中 1131 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
