# 从余弦系数到逐点曲率方程

[`System.Evolution.classical`](../../LengthGrowth/TwoEnds/NeumannClassical.lean) 给出同一演化在每个 $t>0$ 和 $0\le z\le1$ 的时间导数。记区间长度为 $d$，以 $s$ 表示弧长，下标 $t$ 表示固定 $z$ 时的归一化时间导数。则

$$
 V_t=-V_{ssss}-\tfrac52 V^2V_{ss}-3V V_s^2-\tfrac12 V^5+\tfrac12 V+B V_s .
$$

## 为什么包括端点

[全部空间阶数](../NeumannSmoothing/README.zh.md)给出 [`jet`](../../LengthGrowth/TwoEnds/NeumannJet.lean) 所用的 $\partial_s^j V=d^{-j}\partial_z^j V$，其中 $V_s=P$。偶延拓使 $V_s,V_{sss}$ 在两端为零。[右端函数](../../LengthGrowth/TwoEnds/NeumannRhs.lean)在每个正时间闭矩形上连续。

在空间中构造一个[显式原函数](../../LengthGrowth/TwoEnds/ProjectionPrimitive.lean)，其导数等于两种投影被积函数之差乘以 $d$。每个 $\xi=j\pi$ 都使原函数在两端为零，故对应投影相等，包含 $j=0$。

## 先积分再恢复

[逐个频率对时间积分](../../LengthGrowth/TwoEnds/NeumannSwap.lean)，交换有限区间的两次积分。由余弦系数唯一性，曲率增量在整个闭区间上等于右端的时间积分。最后用[微积分基本定理](../../LengthGrowth/TwoEnds/NeumannClassical.lean)对时间求导。此处无需对无穷级数逐项求时间导数，也没有假设初始时刻有四阶空间导数。

## 接续证明

[重构和反射轴](../MovingAxis/README.zh.md)由逐点方程推导左端定向的角度和位置方程。

## 复核

在 [LengthGrowth](../../) 运行 `lake build LengthGrowth.TwoEnds.NeumannClassicalAudit`。本组 6 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1134 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/TwoEnds/NeumannClassicalAudit.lean)覆盖本次导入的 `LengthGrowth.TwoEnds` 中 3699 个声明，其中 2566 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
