# 任意转数的双端非线性匹配方程

[`Motion.equation_seven`](../../LengthGrowth/TwoEnds/EquationSeven.lean) 在加权解空间内证明[研究稿第 4 节](../RotatingFront/AllTurning.md)式 (7) 的三行可以同时满足。给定满足 `Matching.Front` 的剖面，存在 $\eta,C,B>0$，使充分大的 $R$ 和任意满足 $|n\pi|\le R$ 的整数 $n$ 都有下列结论。

取 $L_\pm=R\pm n\pi/2+\omega t$。在[受约束线性右逆](../EquationSix/README.zh.md)选出的解族里，半径 $r=e^{-R/1024}$ 的输入球内恰有一个满足三行方程的输入 $x$，且

$$
 \|x\|\le 2B e^{-R/512}.
$$

该唯一性只针对所选解族中的输入。方程在整个正半时间轴上成立，曲率方程按加权弱导数解释。由此得到光滑闭曲线流还需正时间光滑性、曲线重构与拼接。

## 三行方程

| 条件 | 证明内容 |
|---|---|
| 曲率 | [`sources_small` 与 `source_values`](../../LengthGrowth/TwoEnds/CurvatureMap.lean) 给出全非线性受迫项、两端符号、实值性和压缩界。 |
| 两端长度 | [`span_law`](../../LengthGrowth/TwoEnds/PhysicalLengths.lean) 给出实际长度的导数。两臂保持正长度，均为 $C^1$，位移有[有限极限](../../LengthGrowth/TwoEnds/LengthContinuity.lean)。 |
| 初始闭合 | [`feedback_iff`](../../LengthGrowth/TwoEnds/ClosureData.lean) 把两个初始读数的固定点识别为总转角和端点投影的原始闭合条件。 |

## 曲率映射的最后一项

[五个乘积](../WeightedProducts/README.zh.md)使用各阶弱导数的加权 $L^2$ 范数。剩余项是 $K'Q$。先用[剖面斜率的指数衰减](../../LengthGrowth/TwoEnds/SlopeIntegral.lean)得出 $\|K'\|_2$ 与臂长无关，再将其乘以 $Q$ 的一致界，[`core_difference`](../../LengthGrowth/TwoEnds/CenterDifference.lean) 得到

$$
 e^{\eta t}\|K'(Q_x-Q_y)\|_2
 \le D R^2r e^{-\eta t/2}\|x-y\|.
$$

[`gain_nonlinear`](../../LengthGrowth/TwoEnds/NonlinearLoad.lean) 将六项放入同一空间，Lipschitz 常数至多为 $D' R^2r$，与转数无关。取足够大的 $R$，这个常数不超过 $1/2$。非线性余项在零输入时为零，故[独立误差](../StaticInputs/README.zh.md)控制固定点的大小。

## 接续证明

[移动坐标下的曲率演化](../MovingEvolution/README.zh.md)消去人工权重与受迫项，并识别连续曲率的初始闭合条件。

## 复核

在 [LengthGrowth](../../) 运行 `lake build LengthGrowth.TwoEnds.EquationSevenAudit`。本组 10 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1059 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/TwoEnds/EquationSevenAudit.lean)覆盖本次导入的 `LengthGrowth.TwoEnds` 中 2974 个声明，其中 2091 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
