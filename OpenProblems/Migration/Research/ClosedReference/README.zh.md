# 任意光滑闭浸入的普通参考流

[`closed_forward`](../../Migration/Carrier/Collar/ClosedReference.lean) 以任意光滑、正则、$2\pi$ 周期的平面曲线 $\gamma$ 为初值，构造一条固定的轨迹 $X$。这条轨迹满足

- $X(0,x)=\gamma(x)$，保留初始参数；
- $X$ 关于时间和空间联合光滑，且各时刻均保持空间周期；
- 对每个 $t\ge0$，$X(t,\cdot)$ 是浸入，法向速度等于 $-(k_{ss}+k^3/2)$。

在负时间仅要求光滑周期延拓。转数任意，允许自交。`all_intervals` 证明同一个 $X$ 对每个 $S>0$ 都满足 `Macroscopic.Benchmark S X`，包括在零时刻验证速度和在终点之后保留正长度的光滑区间。

## 初始端点怎样处理

[`state_traces` 和 `speed_traces`](../../Migration/Carrier/Collar/FullVelocity.lean) 从物理时间下的角度、尺度和位置方程归纳出全部时间导数。`extension` 在保留正时间轨迹的同时补足零点左侧的导数。`prescribed` 直接从空间标架核对零时刻的法向力。

`forward_of_journey` 将延拓接在[已有全局解](../ClosedCurveFlow/README.zh.md)上，`Forward.original` 用固定的保向换参恢复原标签。

## 与整体迁移的关系

`reference` 从任意满足 `Shrinking` 的相位轨迹 $Y$ 构造一条从 $Y(0)$ 出发的普通参考流。只要某个时刻 $S>0$ 和单位向量 $\nu$ 满足
$$
 \min_x \langle\nu,X(S,x)\rangle>\langle\nu,\zeta\rangle,
$$
就得到[切换定理](../SingleSwitch/README.zh.md)的全部输入。这里 $\zeta$ 是相位轨迹过去收缩到的点。

**仍待证明的是存在性与严格不等式的组合。** 需要构造具体的简单收缩相位轨迹，并证明从其末态出发的普通流达到上述高度。单独的流存在性不能推出严格不等式。

## 接续证明

[半直线上衰减的傅里叶级数](../HalfLineProduct/README.zh.md)给出两个周期问题共用的逐点乘法和全部空间导数估计。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Collar.ClosedReferenceAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1333 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Collar/ClosedReferenceAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Collar` 中 148 个声明，其中 111 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
