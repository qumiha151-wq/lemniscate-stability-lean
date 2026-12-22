# 离开轨道的初始嵌入与长度极限

[`paired_histories`](../../Migration/Carrier/Release/PairedHistories.lean) 把[联立求出的两条轨道](../ExactRelease/README.zh.md)选成周期数 $N$ 的序列。以下结论针对含离开项的那一条轨道。在固定慢时间 $t$，用 $x=Na$ 参数化，再把空间除以 $N b$，得到 $X_N^{\rm red}$，其中 $b$ 是单周期波的平均水平速度。

## 只要求起始时刻简单

[`Paired.start_slice`](../../Migration/Carrier/Release/EmbeddedRelease.lean) 假设 $A<t<B\le0$ 且 $Y(t)$ 在一个半开周期内单射。所有充分大的 $N$ 都有嵌入的 $X_N^{\rm red}(t)$，并且

$$
X_N^{\rm red}(t)\longrightarrow Y(t)\quad\text{一致收敛},\qquad
L(X_N^{\rm red}(t))\longrightarrow L(Y(t))/b .
$$

关键是 `Paired.vanish`。物理时间为 $\tau=t/\sigma_N$，其中 $\sigma_N=\kappa/N^2$。于是 $(1-\tau)^{-1}=\sigma_N/(\sigma_N-t)\to0$。每个固定阶的空间导数都带有该因子的平方。

`Paired.strict_margin` 还把目标曲线的严格间距条件转移到它的一个统一邻域。此处尚需证明同一条流的后续切片进入这个邻域。

## 整个相位阶段的简单性

如果 $Y$ 在整个紧时间区间内简单，[`embedded_release`](../../Migration/Carrier/Release/EmbeddedRelease.lean) 先用统一的位置界选弦长尺度，再选振幅阈值，最后增大 $N$。所得弦长比的正下界适用于整个开物理时间区间、所有足够小的固定振幅和任意起点的一个半开周期，也给出速度的统一正下界。

## 接续证明

[长时间轨道的高阶空间展开](../SpatialProfile/README.zh.md)在包含时间端点的区间上控制任意指定阶的空间余项。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Release.EmbeddedReleaseAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 746 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Release/EmbeddedReleaseAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Release` 中 401 个声明，其中 301 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
