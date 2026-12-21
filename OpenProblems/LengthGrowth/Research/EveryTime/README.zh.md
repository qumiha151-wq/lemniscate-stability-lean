# 每一时刻的曲率扰动与斜率

[`Motion.all_rows`](../../LengthGrowth/TwoEnds/EveryRow.lean) 从空间弱导数和时间连续的 $H^2$ 数据出发，选出曲率扰动及其斜率的连续代表。两者对空间和时间联合连续，初始时刻也满足外端斜率为零的条件。中心值可以非零。

## 代表怎样确定

对一对相邻的复值 $L^2$ 数据 $f,g$，用已有的迹算子确定中心值 $c$，取

$$
v(s)=\operatorname{Re}c+\int_0^s \operatorname{Re}g(y)\,dy,\qquad 0\le s\le L.
$$

[截面识别](../../LengthGrowth/TwoEnds/SectionRows.lean)先证明它在几乎每个时刻与原数据的实部相符。连续性将这一结论推广到全部非负时刻。[导数公式](../../LengthGrowth/TwoEnds/RowDerivative.lean)在内部给出通常导数，在端点给出单侧导数。

## 与长度无关的估计

取 $b=\max(0,s-1)$。当 $L\ge1$ 时，区间 $[b,b+1]$ 位于臂内且包含 $s$。比较点值和该区间上的平均值，[`observe_bound`](../../LengthGrowth/TwoEnds/LocalWindow.lean) 得到

$$
|v(s)|\le\|f\|_2+\|g\|_2.
$$

[两端的取向](../../LengthGrowth/TwoEnds/SignedArms.lean)分别为 $+1,-1$。将左臂曲率和坐标同时取反后，两臂都能以正端剖面为基准。设 $C$ 控制该臂的线性映射，$x,y$ 是两组输入。去除时间权重后，[`Wing.low_diff`](../../LengthGrowth/TwoEnds/ArmBounds.lean) 给出

$$
\sup_{0\le s\le L(t)} |\partial_s^j(v_x-v_y)(t,s)|
\le 2C e^{-\eta t}\|x-y\|,\qquad j=0,1.
$$

同一文件给出长度位移差的界 $C\|x-y\|/\sqrt\eta$。

## 接续证明

[移动坐标与非局部余项](../PrimitiveSplit/README.zh.md)证明原函数分解和端点速度公式。

## 复核

在 [LengthGrowth](../../) 运行 `lake build LengthGrowth.TwoEnds.EveryTimeAudit`。本组 9 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1000 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/TwoEnds/EveryTimeAudit.lean)覆盖本次导入的 `LengthGrowth.TwoEnds` 中 2436 个声明，其中 1692 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
