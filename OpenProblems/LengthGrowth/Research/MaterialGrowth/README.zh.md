# 任意转数的光滑纯法向流

[`Motion.smooth_all_turns`](../../LengthGrowth/TwoEnds/MaterialGrowth.lean) 证明存在同一个 $c>0$，使每个整数 $j$ 都有一条转数为 $j$ 的光滑闭浸入，沿纯法向自由弹性流演化，并满足

$$
 \lim_{t\to\infty}\frac{L(t)}{t^{1/4}\log t}=c,\qquad
 \lim_{t\to\infty}\frac{L(t)}{t^{1/4}}=+\infty.
$$

因此每个转数类都给出四次根长度上界的反例。定理的输入中没有剖面、线性逆或解的存在性假设。

## 定理怎样描述几何

[`Material`](../../LengthGrowth/TwoEnds/MaterialLoop.lean) 中 $X,Y$ 周期为 $4$，实值切角满足 $\theta(t,u+4)=\theta(t,u)+2j\pi$。速度 $V$ 严格为正，$T=(\cos\theta,\sin\theta)$。方程为

$$
 (X_u,Y_u)=VT,\quad \theta_u=VK,\quad K_u=VP,\quad P_u=VS,
$$

$$
 (X_t,Y_t)=(S+K^3/2)(\sin\theta,-\cos\theta).
$$

[`SmoothFlow`](../../LengthGrowth/TwoEnds/MaterialRestart.lean) 还要求两个坐标在每个 $t\ge0$ 的点具有时空联合光滑性，包括重新选取的初始时刻。

## 证明路线

1. 对[反射后的闭曲线](../DrivenGrowth/README.zh.md)，验证[接缝处的联合连续性](../../LengthGrowth/TwoEnds/DoubleLocal.lean)与[所需空间导数](../../LengthGrowth/TwoEnds/DoubleRows.lean)。
2. 在归一化时间中解[周期参数的常微分方程](../../LengthGrowth/TwoEnds/DoubleLabels.lean)。映射导数严格为正，平移一个周期仍是同一圆周上的参数。
3. [沿参数求导](../../LengthGrowth/TwoEnds/CarriedArc.lean)抵消两个坐标中的切向项。[换参前后长度相同](../../LengthGrowth/TwoEnds/MaterialArc.lean)，故保留增长常数。
4. [空间各阶导数的连续性](../../LengthGrowth/TwoEnds/MaterialSpace.lean)提供归纳起点。[Frenet 公式](../../LengthGrowth/TwoEnds/MaterialFrenet.lean)从坐标导数恢复速度、单位切向、曲率及弧长导数。用纯法向方程[逐阶提高时间正则性](../../LengthGrowth/TwoEnds/MaterialSmooth.lean)，最后将物理起点平移一个单位。

## 接续证明

[每时刻六个简单拐点](../SixAllTurns/README.zh.md)把曲率的三个内部零点和反射出的三个零点落实到同一条光滑轨道上。

## 复核

在 [LengthGrowth](../../) 运行 `lake build LengthGrowth.TwoEnds.MaterialGrowthAudit`。本组 12 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1164 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/TwoEnds/MaterialGrowthAudit.lean)覆盖本次导入的 `LengthGrowth.TwoEnds` 中 3969 个声明，其中 2764 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
