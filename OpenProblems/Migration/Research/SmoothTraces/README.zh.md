# 方程怎样给出各阶端点导数

[`RightJets`](../../Migration/Carrier/Collar/TraceCalculus.lean) 按时间求导次数递归定义。零阶要求空间各阶导数联合连续。高一阶还要在开时间区间找到时间导数，并证明它有上一阶的性质。

`RightJets.sequence` 把每阶各自成立的结论整合成一列相容的导数。开区间内时间导数唯一，因此为第一阶挑选一个延拓后，它自动满足每个有限阶的要求。

## 只用一阶规则

`RightJets.map` 对光滑复合只使用一阶链式法则。每次把 $X$ 和它的时间导数 $Y$ 组成一对，下一步就对 $(X,Y)\mapsto Df(X)Y$ 归纳。这也涵盖非零点的取倒数、标量乘法和实向量值函数。

[`RightJets.jet` 和 `RightJets.integral`](../../Migration/Carrier/Collar/SmoothTraces.lean) 分别处理空间求导和以空间变量为上限的积分。前者借助积分恒等式交换求导次序，后者直接在积分号下求导。

`RightJets.extend` 保留方程给定的第一阶速度。如果速度具备以上各阶性质，位置就可以从零时刻向左作光滑周期延拓，延拓后在零时刻的双侧导数等于该速度的初值。

## 接续证明

[任意光滑闭浸入的普通参考流](../ClosedReference/README.zh.md)把端点延拓应用到闭曲线的全局自由流。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Collar.SmoothTracesAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 837 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Collar/SmoothTracesAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Collar` 中 110 个声明，其中 79 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
