# 去程的位置误差与应力极限

[`Strip.tracking`](../../SolitonClassification/Ray/LineTracking.lean) 给出了物理坐标中的一致误差界。固定初段尺度 $L$ 后，这个界与去程长度无关。

沿用 $s=r^3$ 的换元，终点在物理弧长 $R^3$。令 $\beta=\theta((R/2)^3)$，$e_\beta=\exp(i\beta)$。在[初值盒](../RayLaunch/README.zh.md)与[长段约束](../RayEnergy/README.zh.md)下，取 $R\ge2L$，对所有 $0\le s\le R^3$ 有

$$
|X(s)-s e_\beta|\le 7+2L^3+32L^4,
\qquad |S(s)|\le2R^2 .
$$

## 证明

1. 从支撑坐标[重建平面曲线](../../SolitonClassification/Ray/PlaneRay.lean)。令 $T=e^{i\theta}$，$X=(G-iF)T$，$S=(k^2/2+iv)T$，可直接验证 $X'=T$，$S'=iFT$。
2. [比较切向量](../../SolitonClassification/Ray/BearingError.lean)。令 $D(i,j)=\exp((i^4-j^4)/4)$ 和 $m=D(L,R/2)+D(R/2,R)$。由角度估计可得 $|T(r^3)-e_\beta|\le D(L,r)+D(r,R)+m$，其中 $R^3m\le32L^4$。
3. [积分位移误差](../../SolitonClassification/Ray/LineBarrier.lean)。函数 $3(1+D(r,R)-D(L,r))+r^3m$ 的导数支配位置误差的变化速率。对初段使用[单位速度估计](../../SolitonClassification/Ray/LineError.lean)，即可得到全段的界。
4. [应力界](../../SolitonClassification/Ray/StressTracking.lean)来自初段控制和归一化曲率坐标的上界。

## 极限

[`Bench.outbound`](../../SolitonClassification/Ray/ScaledOutbound.lean) 给出单位区间上的误差，其中位置按 $R^3$ 缩放，应力按 $R^6$ 缩放。[`Bench.outgoing_limit`](../../SolitonClassification/Ray/OutgoingLimit.lean) 因而证明，沿任意 $R\to\infty$、$\beta\to b$ 的参数族，

$$
X(R^3t)/R^3\longrightarrow t e^{ib},\qquad S(R^3t)/R^6\longrightarrow0
$$

在 $0\le t\le1$ 上一致成立。这里的极限只涉及去程。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Ray.RayTrackingAudit`。本组 9 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 85 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Ray/RayTrackingAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Ray` 中 567 个声明，其中 391 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
