# 从初始匹配到演化中的固定轴

[`System.Evolution.aligned`](../../LengthGrowth/TwoEnds/EvolutionAxis.lean) 将两条初始匹配方程落实到实际构造出的演化。对同一解和任意 $t\ge0$，

$$
 \theta(t,1)-\theta(t,0)=n\pi,\qquad X(t,0)=X(t,1)=0 .
$$

## 两次换元

1. [初始曲率](../../LengthGrowth/TwoEnds/InitialReading.lean)在中心连续。两个外向参数覆盖整个单位区间，初始坐标修正为零，故 $V(0,z)=k((l+m)z-m)$。左半段同时反转弧长与曲率符号。
2. [转角和水平位移](../../LengthGrowth/TwoEnds/UnitReading.lean)使用同一变量 $s=(l+m)z-m$。取初始角常数 $-\int_0^{-m}k$，让左端点切向水平。先前的[公共轴等价条件](../../LengthGrowth/TwoEnds/AxisCondition.lean)随即给出两端的水平坐标相等。

[守恒结果](../MovingAxis/README.zh.md)把这两条初始等式延续到任意时间。存在性定理 [`aligned_solution`](../../LengthGrowth/TwoEnds/EvolutionAxis.lean) 仍以 `Matching.Front` 为输入，对充分大的 $R$ 同时适用于所有满足 $|n\pi|\le R$ 的整数。

## 接续证明

[任意整数转数的反射闭曲线](../DrivenGrowth/README.zh.md)保留转角增量并给出同一对数长度增长率。

## 复核

在 [LengthGrowth](../../) 运行 `lake build LengthGrowth.TwoEnds.EvolutionAxisAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1144 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/TwoEnds/EvolutionAxisAudit.lean)覆盖本次导入的 `LengthGrowth.TwoEnds` 中 3778 个声明，其中 2629 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
