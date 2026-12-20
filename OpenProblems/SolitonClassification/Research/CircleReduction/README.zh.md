# 应力退化时的平均漂移

这一组证明计算[第三节](../HighStress/ThreeShapes.tex)所需的最高次平均项。核心是把四次矩写成一个常数加上多项式的导数。这样可以直接在极限圆上计算，也能处理圆经过原点的情况。

## 圆周恒等式

取实常数 $k\ne0$。若 $X^2+Y^2=kY$，沿向量场

$$
\dot X=(k-2Y)/3,\qquad \dot Y=2X/3
$$

有

$$
Y^4=\frac{35}{128}k^4+
\frac{d}{dt}\left[-X\left(\frac38Y^3+\frac7{16}kY^2+
\frac{35}{64}k^2Y+\frac{105}{128}k^3\right)\right].
$$

[`moment_four`](../../SolitonClassification/Gap/CircleMoment.lean) 只使用圆的方程。[`potential_d`](../../SolitonClassification/Gap/DifferentiatedMoment.lean) 则证明沿可微路径的链式法则。

## 对二阶平均项的应用

[`reduce_real` 和 `reduce_imag`](../../SolitonClassification/Gap/FourthPrimitives.lean) 对任意一组六个三次漂移系数成立。最高次的实部完全化为导数，虚部只剩下 $-16\beta Y^5/35$。其中

$$
\beta=\frac{3B+5C+R+15S}{8}=\frac{23}{36}-\frac74\gamma^2>0.
$$

右边第二个等号和正性来自[代入实际系数](../../SolitonClassification/Gap/LeadingMoment.lean)。圆周公式中的 $35/128$ 和这里的 $16/35$ 相乘只留下 $1/8$。

[`polar_residue`](../../SolitonClassification/Gap/PolarResidue.lean) 单独核对了零点。引入 $X=qx,Y=qy$ 后，[`normalized_identity`](../../SolitonClassification/Gap/BoundedFlux.lean) 在 $q=0$ 也成立。[`action_limit`](../../SolitonClassification/Gap/FluxLimit.lean) 在明确的收敛条件下给出归一化漂移的极限。实际曲线需要另证这些条件，单凭本组恒等式还推不出应力间隙。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Gap.CircleReductionAudit`。本组 9 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1653 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Gap/CircleReductionAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Selected.Gap` 中 102 个声明，其中 77 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
