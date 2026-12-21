# 双端曲率在固定区间上的闭合系统

[`Motion.neumann_solution`](../../LengthGrowth/TwoEnds/NeumannFlow.lean) 从研究稿的前沿假设推出固定区间上的解。统一参数仍适用于充分大的 $R$ 及所有 $|n\pi|\le R$ 的转数。系统由[余弦系数方程](../NeumannModes/README.zh.md)和以下关系组成。

## 空间导数、长度和输运

记归一化坐标为 $z\in[0,1]$，实际总长为 $d$，曲率为 $V$，弧长斜率为 $P$。设

$$
 E=d\left(P^2+\frac{1-V^4}{2}\right).
$$

则 $V_z=dP$，且

$$
 d'=-\int_0^1 E\,dz,\qquad
 B(z)=-V(z)P(z)+\int_0^z E(y)\,dy-z\int_0^1 E(y)\,dy.
$$

在两端 $P=B=0$。这些空间关系自初始时刻成立，时间导数在正时间取值。长度与输运都可以从同一份低阶曲率数据计算。

## 证明路径

[单臂原函数](../../LengthGrowth/TwoEnds/ArmIntegral.lean)先分别在两侧成立。[拼接积分](../../LengthGrowth/TwoEnds/JoinedIntegral.lean)保留中心锚点，再将积分下限改到左端。[整体斜率和端点条件](../../LengthGrowth/TwoEnds/WholeSlope.lean)及[总长与输运公式](../../LengthGrowth/TwoEnds/WholePrimitive.lean)消去中心位置。到这一步，正则性证明只需处理固定区间系统。

## 接续证明

[全部空间阶数](../NeumannSmoothing/README.zh.md)由一阶曲率控制逐次推出任意阶正时间空间正则性。

## 复核

在 [LengthGrowth](../../) 运行 `lake build LengthGrowth.TwoEnds.FixedNeumannAudit`。本组 6 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1116 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/TwoEnds/FixedNeumannAudit.lean)覆盖本次导入的 `LengthGrowth.TwoEnds` 中 3593 个声明，其中 2479 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
