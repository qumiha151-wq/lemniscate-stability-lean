# 任意转数闭浸入的一条全局自由弹性流

[`global_closed`](../../Migration/Carrier/Ordinary/ClosedCurveFlow.lean) 的输入为光滑、正则、$2\pi$ 周期的曲线 $\gamma:\mathbb R\to\mathbb C$。无需指定转数，也无需单射。

结论先选定一对函数 $(X,V)$，再对每个有限时长 $T>0$ 验证 `ElasticSlab`。这意味着

- $X(0,x)=\gamma(x)$ 对原参数逐点成立；
- $X$ 在每个闭时间段上联合连续，各时刻的曲线均周期、正则，至少有五阶连续空间导数；
- 在所有正时刻，位置对时间和空间联合光滑，并满足
$$
 X_t=V\mathbf T-(k_{ss}+k^3/2)\mathbf N .
$$
这里 $V$ 是切向速度，$s$ 为弧长。

## 如何得到同一个解

[`PhysicalJourney` 文件](../../Migration/Carrier/Ordinary/PhysicalJourney.lean) 选取物理时钟的逆映射，恢复等速曲线及其各阶空间导数。`Journey.start` 固定初始点的位置和整条曲线的标签。

[`Journey.prolong`](../../Migration/Carrier/Ordinary/ClosedCurveFlow.lean) 延长已有解，在原时间段上保持位置和切向速度。`Journey.entire` 逐次延拓使终点趋于无穷，利用重叠区间的一致性拼成一个解。最后用同一个保向换参的逆映射恢复原始标签。

## 结论范围

这里证明了光滑闭浸入的自由流存在性。上面的光滑性与速度公式在正时间陈述。比较定理在初始端点使用双侧光滑延拓，这一步单独处理。迁移还需证明特定初值演化后的最低高度严格超过收缩点。

## 接续证明

[保持周期的光滑端点插值](../PeriodicBorel/README.zh.md)给出保持空间周期的光滑延拓工具。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Ordinary.ClosedCurveFlowAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1285 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Ordinary/ClosedCurveFlowAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Ordinary` 中 262 个声明，其中 202 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
