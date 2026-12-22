# 两个接缝处的联合光滑性

[`smooth_inside`](../../Migration/Carrier/Smoothing/JointRegularity.lean) 证明，等速演化在 $(a,b)\times\mathbb R$ 上是 $C^\infty$ 的。对三段自由运动，两处原接缝均为这个开区间的内点。`interior_slab` 因此可以在任意内部闭时间段上调用，即使该时间段跨越接缝。

## 为什么能交换偏导

已知 $X_t=V$。固定一段内部时间区间，用
$$
 X(t,x)=X(l,x)+\int_l^t V(s,x)\,ds
$$
先对空间变量求导，再对时间变量求导。[`exchange`](../../Migration/Carrier/Smoothing/JointGain.lean) 由 $V$ 和 $V_x$ 的连续性得到 $(X_x)_t=V_x$。重复这个过程得到每一阶的时间方程。

## 如何逐阶提高时间正则性

令 `Rows` 表示各阶空间导数都具有 $j$ 阶联合正则性。正时间的空间估计给出 $j=0$。[`Rows.integral`](../../Migration/Carrier/Smoothing/SpatialPrimitives.lean) 证明取空间原函数保持这一性质，积分上限可以随空间位置移动。等速坐标的逆标记就是恒等映射，通量平均因此也能用同一条积分引理处理。

`velocity_rows` 把上述性质从位置传到速度。`Rows.gain` 用偏导交换公式把位置的联合正则性从 $j$ 提高到 $j+1$，遂可归纳。

本结论仍保留等速参数下的切向速度。要得到纯法向演化，还需沿曲线重新选择随时间移动的参数。

## 接续证明

[一次切换与任意大的相对间隔](../SingleSwitch/README.zh.md)解周期特征方程消去切向速度，并列出构造任意大相对间隔仍需的输入。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Smoothing.JointRegularityAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 832 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Smoothing/JointRegularityAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Smoothing` 中 169 个声明，其中 157 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
