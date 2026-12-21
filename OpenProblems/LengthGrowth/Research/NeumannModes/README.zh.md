# 整段曲率的余弦系数方程

[`System.Evolution.modal` 和 `Neumann.Data.Modal.law`](../../LengthGrowth/TwoEnds/CosineSystem.lean) 将[两臂的积分公式](../CosineEvolution/README.zh.md)化为固定区间上的标量常微分方程。令 $z\in[0,1]$，$d$ 为两臂的实际总长，$V$ 为按从左到右方向读取的曲率，$P$ 为其弧长斜率，$B$ 为减去端点线性插值的输运系数。

对 $\xi=n\pi$，$n\ge0$，记 $c_\xi=\int_0^1 V\cos(\xi z)\,dz$。每个正时间都有

$$
 c_\xi'+d^{-4}\xi^4 c_\xi=
    \int_0^1 H\cos(\xi z)\,dz
    +\xi\int_0^1 Q\sin(\xi z)\,dz ,
$$

其中

$$
 H=2VP^2-\tfrac12 V^5+\tfrac12 V+BP,\qquad
 Q=-\tfrac52 d^{-1} V^2P .
$$

这里 $n$ 只用来标记频率，与曲线转数无关。

## 从两臂到一个区间

* [向外坐标的逆](../../LengthGrowth/TwoEnds/OutwardInverse.lean)用严格单调性证明对位置与时间联合连续。[拼接](../../LengthGrowth/TwoEnds/GluedFields.lean)和[双向读取](../../LengthGrowth/TwoEnds/GridRead.lean)覆盖整个单位区间。
* [有向曲率、斜率与原函数](../../LengthGrowth/TwoEnds/SignedReading.lean)的左臂符号依次为负、正、负。[积分换元](../../LengthGrowth/TwoEnds/CoordinateIntegral.lean)还保留了左臂区间的逆向。
* [固定区间数据](../../LengthGrowth/TwoEnds/NeumannCoefficients.lean)及[衰减项分离](../../LengthGrowth/TwoEnds/NeumannForcing.lean)给出上式。[`Evolution.rate_eq`](../../LengthGrowth/TwoEnds/ModeReadings.lean)核对两种表示的右侧完全相同。

## 接续证明

[固定区间上的闭合系统](../FixedNeumann/README.zh.md)给出长度和输运系数的积分表达式。

## 复核

在 [LengthGrowth](../../) 运行 `lake build LengthGrowth.TwoEnds.NeumannModesAudit`。本组 10 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1111 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/TwoEnds/NeumannModesAudit.lean)覆盖本次导入的 `LengthGrowth.TwoEnds` 中 3544 个声明，其中 2443 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
