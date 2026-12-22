# 等速方程与严格间隙

[`free_transfer`](../../Migration/Carrier/ArcGauge/EqualPassage.lean) 把已有的三段自由运动改写成一条等速演化。新曲线 $Y$ 保留每个时刻的像集和初始长度。若原曲线初始嵌入、终点在指定方向上有严格间隙，则原来的分隔直线、倍数 $B$ 及余量 $\delta$ 全部可用。`segment_transfer` 对任意固定惩罚系数的一段运动给出同样的结论。

## 为什么没有损失空间导数

令 $p(x)$ 表示原参数中与新坐标 $x$ 对应的点，$\lambda=L/(2\pi)$。由 $p'=\lambda/|X'\circ p|$ 归纳，每一步只需对正数取逆并作复合。[`transport_slab`](../../Migration/Carrier/ArcGauge/IntrinsicTransport.lean) 保留已知的任意有限阶空间导数及其时间连续性。`pull_arc` 给出
$$
 D_{s,Y}(f\circ p)=(D_{s,X}f)\circ p .
$$
取单位切向量和曲率为 $f$，可得曲率、其前两阶弧长导数以及弯曲力的换元公式。

## 新方程只用当前的曲线

[`select_vector`](../../Migration/Carrier/ArcGauge/EqualEvolution.lean) 证明切向通量和它的弧长平均都减去同一项，因而它们的差不依赖原点。记 $v=\kappa k-k_{ss}-k^3/2$，其中 $\kappa$ 是惩罚系数。新方程为

$$
 Y_t=vN+G T,\qquad
 G_x=\lambda k v+\lambda',\qquad
 \int_0^{2\pi} G\,dx=0 .
$$

这里 $G$ 在 Lean 中直接定义为原函数减去其平均。`equal_across` 在两个接缝也给出同一速度公式。`equal_segment` 处理整段系数固定的情形。

以上结论以分段运动和端点间隙为输入。能否进一步得到正时间的任意阶光滑性，取决于该方程的正则性估计。

## 接续证明

[四阶主项与三阶余项](../ThirdOrderBound/README.zh.md)用曲率和其弧长导数的乘积修正切向通量，使剩余部分至多消耗三阶。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.ArcGauge.EqualPassageAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 824 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/ArcGauge/EqualPassageAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.ArcGauge` 中 253 个声明，其中 201 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
