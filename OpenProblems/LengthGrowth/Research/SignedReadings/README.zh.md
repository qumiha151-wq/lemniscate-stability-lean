# 两个有符号闭合条件的 Fréchet 导数

[`Closing.closure_derivative`](../../LengthGrowth/TwoEnds/ClosureDerivative.lean) 在两个半直线 $L^2$ 空间的乘积上证明[第 3 节](../RotatingFront/AllTurning.md)所需的导数和余项估计。输入取实部。两侧用向外坐标，但对扰动的数值保留原来的符号。

## 几何与符号

设右长为 $l$，左长为 $m$，转数 $n\in\mathbb Z$。约束是总转角减 $n\pi$ 和两端位置沿各自切线的投影之差，后者带因子 $\cos(n\pi)$。[`closed_iff`](../../LengthGrowth/TwoEnds/ReadingMatch.lean) 证明两项均为零等价于拼接函数的有符号闭合条件。

记 $w_l,w_m$ 为两侧各自的正向权函数。对扰动 $u=(u_+,u_-)$，导数为

$$
\beta u=\left(
\int_0^l u_+ +\int_0^m u_-,\quad
\int_0^l w_l u_+ -\cos(n\pi)\int_0^m w_m u_-
\right).
$$

[法向投影公式](../../LengthGrowth/TwoEnds/SignedWeights.lean)核对了这两个权函数与 $X(x)\cdot N(b_\pm)$ 的关系。负端的坐标反向改变了积分方向，反射曲率又改变了扰动的符号。

## 界与余项

设 $l,m\ge1$，以最大值作为两个 $L^2$ 空间的乘积范数。存在仅依赖轮廓的 $D$，使 $\|\beta\|\le(1+D)(\sqrt l+\sqrt m)$。设 $E$ 是减去常数项和一次项后的余项。[精确展开](../../LengthGrowth/TwoEnds/SignedTaylor.lean)给出

$$
\|E(u)\|\le(l^2+m^2)\|u\|^2,\qquad
\|E(u)-E(v)\|\le(l^2+m^2)(\|u\|+\|v\|)\|u-v\|.
$$

这一估计同时控制两个坐标，常数不依赖 $n$。将两个初始约束同时加入[演化右逆](../PhysicalInverse/README.zh.md)还需构造满足方程的校正方向。

## 复核

在 [LengthGrowth](../../) 运行 `lake build LengthGrowth.TwoEnds.SignedReadingsAudit`。本组 9 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 920 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/TwoEnds/SignedReadingsAudit.lean)覆盖本次导入的 `LengthGrowth.TwoEnds` 中 1545 个声明，其中 1131 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
