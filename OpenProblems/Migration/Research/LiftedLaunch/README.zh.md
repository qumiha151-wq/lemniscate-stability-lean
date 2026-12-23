# 任意转角增量的局部演化

[`launch`](../../Migration/Carrier/Ordinary/LiftedLaunch.lean) 对每个固定实数 $m$，从光滑角度 $\theta(x)=mx+f(x)$ 出发构造归一化时间下的解。$f$ 是 $2\pi$ 周期函数。解在同一正时间段上具有所有阶空间导数，且这些导数联合连续到初始时刻。存在时间只依赖 $m$ 和初始量
$$
 \sum_{n\in\mathbb Z}(1+n^2)|\widehat f_n|
$$
的一个上界。闭曲线的应用取整数 $m$，正负号均可。

## 非零转数改变哪些项

一阶导数为 $m+f_x$。二阶以上的导数与周期部分相同。等速角度方程中的应力为
$$
 \theta_{xx}^2-\tfrac12\theta_x^4.
$$
因此计算四次项、应力原函数和切向速度时都必须保留 $m$。`geometric` 验证重构后的每一项。

[`force_bounds`](../../Migration/Carrier/Ordinary/AngularStep.lean) 把 $|m|$ 加到谱范数的半径中。在同一个转数类中取差时，常数项相消。`common_time` 给出保持实值对称性的压缩映射。

[`all_orders` 和 `time_derivative`](../../Migration/Carrier/Ordinary/AngularMoments.lean) 利用四阶耗散对积分公式逐阶加权，再对级数求时间导数。上面的存在时间在这一过程中保持不变。

此处证明的是角度方程的局部解。闭曲线的延拓还要控制长度、弯曲能量和重启所需的谱范数。

## 接续证明

[转数如何控制长度和时间](../WoundLength/README.zh.md)用完整角度的能量耗散控制几何尺度与物理时间。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Ordinary.LiftedLaunchAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 378 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Ordinary/LiftedLaunchAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Ordinary` 中 73 个声明，其中 53 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
