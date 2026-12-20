# 一族转数为一的解及其弧长质心

[两个总定理](RadialCentroid/CentroidTheorem.lean)分别给出初始形状的渐近公式和实际曲线流的结论。整个构造使用[直径极限中的原始膨胀解](../../../SolitonClassification/Research/DiameterTheorem/README.zh.md)，不需要数值积分。

## 一条流与一族流

`radial_centroid` 构造无穷多条光滑闭浸入解，满足纯法向自由弹性流方程。每条初始曲线的切向角在最小周期内增加 $2\pi$。不同初始图像即使允许平移、旋转、反射和缩放也不重合。统一旋转坐标后，弧长质心满足

$$\overline X_n(t)=\big((1+4t)^{1/4}b_n,0\big),\qquad b_n>0,\qquad b_n\longrightarrow+\infty.$$

固定 $n$，质心的范数随时间趋于无穷。最后一个极限比较的是不同初始形状。曲线整体是否远离每个紧集属于[整体迁移](../../../Migration/)问题。

## 初始系数

取 $A^2=\max |S|$，在任意最大点取 $e=S/|S|$，$J$ 表示逆时针转九十度。`diameter_moment` 证明了[英文稿](../Analytic/RadialCentroid.md)的公式（1）

$$
\frac{|\overline X\cdot Je|}{A^{1/3}}
\ \longrightarrow\ \frac{\pi D |c_*|}{2\omega\Lambda_*}>0,\qquad
D=\sqrt{3\gamma},\quad\omega=\sqrt{\gamma/3},\quad
\Lambda_*=2D(1+1/\gamma),\quad c_*=D^{1/3}C_{\rm f}.
$$

这里 $C_{\rm f}\le-1/100$ 是[唯一进入轨道的横向常数](../../../SolitonClassification/Research/SignedTransverse/README.zh.md)。证明对最大点的选择没有连续性或唯一性要求。

## 如何直接算平均

1. [反射](RadialCentroid/ReflectionMean.lean)消去横坐标积分。纵坐标整圈平均等于半圈平均。沿用分类工程的尺度 $R$，半周期为 $R^3(1+t_*)$。[换元](RadialCentroid/ArclengthWeights.lean)后两段的相对权重为 $1:t_*$。
2. [一致收敛](RadialCentroid/AverageLimit.lean)允许直接积分。去程的纵坐标除以 $R$ 后趋于零。回程的极限是半圆的纵坐标乘一个常数。[半圆面积](RadialCentroid/TransverseMoment.lean)给出
   $$\frac{b_n}{R_n}\to\frac{\pi(-C_{\rm f})}{4\omega(1+1/\gamma)}.$$
3. 由 $A/R^3\to 1/D$ 得到[尺度换算](RadialCentroid/CentroidScale.lean)。应力峰值方向趋于负实轴，[正交投影](RadialCentroid/PeakProjection.lean)给出公式（1）。
4. [固定旋转](RadialCentroid/RotatedState.lean)将纵坐标变成第一坐标。[消除切向速度](RadialCentroid/ExpandingFamily.lean)后，[弧长积分](RadialCentroid/CentroidVector.lean)给出质心的精确向量公式。[初始图像](RadialCentroid/DistinctImages.lean)和[转角](RadialCentroid/InitialTurning.lean)直接由实际流在 $t=0$ 的参数式核对。

## 复核

本目录是单独的 [Lake 工程](lakefile.lean)，通过相对路径导入[自相似解分类](../../../SolitonClassification/)和[质心逃逸](../../)两份工程。请保留其目录结构。在本目录运行 `lake build RadialCentroid.RadialFlowAudit`。

[核验记录](verification.json)包括 13 个新模块。每个模块用 Lean 4.33.1 编译，无警告。依赖图共 1435 个模块，旧依赖经哈希比对后复用。[公理检查](RadialCentroid/RadialFlowAudit.lean)覆盖 `ClosedSimilarity.Limits.Ray.Centroid` 中 119 个声明，含 103 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
