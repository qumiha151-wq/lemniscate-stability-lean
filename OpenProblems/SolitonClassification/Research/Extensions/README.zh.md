# 从镜像照片到自相似解

[时间序列判据](../../SolitonClassification/Extensions/Mirrors.lean) · [有限分块与连通分支](../../SolitonClassification/Extensions/Projection.lean) · [核验记录](verification.json)

这里补充[解析分类稿](../Analytic/Analytic.tex)第 2 节和第 9 节的两项推论。曲线允许自交，不限制曲率符号和转数。

## 可以在相邻的观测时刻翻转图形

设自由弹性流在一列趋于零的正时刻与一个固定的非平凡紧集相似。每次允许不同的平移、旋转、缩放和镜像。定理 `reflected_sequence` 证明初值满足自相似微分方程，能产生实际的光滑自相似流，而且有唯一的五元组编号。

更一般地，每次还可以从有限多个非平凡紧集里任选一个作为模板。只要在任意接近零的正时间都能观察到这样的截面，就能恢复同一结论。反过来，任何自相似初值都有满足此条件的流。见 `finite_snapshots` 和 `snapshots_classified`。

证明只需两次有限选择。先选在任意小正时间仍出现的模板，再固定平面定向。若这一定向为反向，就一次性把模板关于实轴反射。于是原有的[正向序列定理](../../SolitonClassification/MomentEquivalence.lean)适用。结论针对初值。这里没有假定任意两条同初值的流必然相同。

## 删去长度坐标后仍有有限个分支

记五元组为 $(L,q)$，其中 $L$ 是归一化长度，$q$ 有四个实坐标。保留方向与覆盖次数时用全五元组，去掉重复遍历和进一步识别镜像时各自用四元组。定理 `length_domains` 同时证明，在任意上界 $L\le M$ 下，三个参数域均满足以下结论。

- 都能分成有限个互不重叠的参数块。每块由维数不超过四的整个开单位立方体单射参数化，允许零维单点。正向映射与局部坐标读出均为实解析。
- 都只有有限多个连通分支和道路连通分支。

证明先在五维中分开处理圆与非圆的极限。投影到四维时，把可取长度限制在紧区间 $[0,M]$，在返回函数的零点上检查其余条件。单位速度排除了任意短的正周期，所以关于长度的解析函数不可能恒为零。用[单变量解析消去](../../SolitonClassification/Preparation/Projection.lean)和[有限分块](../../SolitonClassification/Preparation/Adapted.lean)即可。不需要先假定最短周期在整个参数域上连续。

`energy_domains` 和 `energy_turn_domains` 还给出了固定能量上界，以及同时指定转数时的相同结论。四元组的能量和转数均按其规范代表的最短周期计算。有限分块允许正维连续族。

## 核验

在 SolitonClassification 项目内运行

```sh
lake build SolitonClassification.Extensions.BandAudit
```

使用 Lean 4.33.1。递归依赖图共 391 个模块。三个新增模块经编译检查，已有依赖按源码、编译产物及直接导入的散列值核对。新增命名空间内核对了 29 项声明，其中 23 项是定理。公理检查仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
