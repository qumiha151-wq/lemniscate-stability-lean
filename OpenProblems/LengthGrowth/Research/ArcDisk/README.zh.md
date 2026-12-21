# 中心收敛与全弧位置估计

在归一化的有向弧长坐标 $s\in[-\ell_-,\ell_+]$ 上，把曲线写成复数 $Z(s)$，令 $C=Z(0)$，$\theta_c$ 为中心切线角。记 $U$ 为参考曲率，$P$ 为剖面在切向标架中的坐标，$\Theta(s)=\int_0^s U$，$X_U=e^{i\Theta}P$。

[`Evolution.tracking`](../../LengthGrowth/TwoEnds/LinearTracking.lean) 在全弧上给出

$$
 |Z(s)-C-e^{i\theta_c}X_U(s)|\le 2(A+1)|s|\varepsilon,
 \qquad \varepsilon=e^{-\eta\tau}/100 .
$$

$A$ 只需满足剖面的圆形渐近估计。误差界只含距离的一次方，在中心处为零。

## 为什么只需一次方

令 $T=e^{i\theta}$ 为实际单位切向量。剖面的方程为 $P'=1-iUP$。[直接求导](../../LengthGrowth/TwoEnds/FrameResidual.lean)时，实际曲线和参考曲线的单位切向量项抵消，留下

$$
 (Z-TP)'=i(U-k)TP.
$$

由 $P(0)=0$ 和 $|P|\le A+1$ 得到第一项误差。再用[角度偏差](../../LengthGrowth/TwoEnds/ProfileTracking.lean) $|\theta-\theta_c-\Theta|\le |s|\varepsilon$ 替换切向量，得到同样大小的第二项误差。

## 中心的位置

[左端点高度](../OuterHeight/README.zh.md)趋于 $1$。以中心为起点，沿[两条有向弧](../../LengthGrowth/TwoEnds/SignedRays.lean)分别走到外端点。左臂反向后末端切线固定，[末端偏差](../../LengthGrowth/TwoEnds/CentreEstimate.lean)给出

$$
 |C|\le \ell_-\varepsilon(A+2)+9A e^{-\ell_-/8}+|h-1|.
$$

因此[中心趋于原点](../../LengthGrowth/TwoEnds/CentreLimit.lean)。两臂总长乘以 $\varepsilon$ 趋于零，故即使不扣除中心平移，[全弧误差也一致趋于零](../../LengthGrowth/TwoEnds/UniformTracking.lean)。结合有限时间上的紧性，可取一个[固定圆盘](../../LengthGrowth/TwoEnds/ArcDisk.lean)容纳所有 $\tau\ge1$ 时刻的归一化原弧。

## 接续证明

[任意整数转数的联合极限定理](../AllTurnLimits/README.zh.md)把圆盘界和弧长分布极限落实到同一条纯法向解上。

## 复核

在 [LengthGrowth](../../) 运行 `lake build LengthGrowth.TwoEnds.ArcDiskAudit`。本组 13 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1245 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/TwoEnds/ArcDiskAudit.lean)覆盖本次导入的 `LengthGrowth.TwoEnds` 中 4277 个声明，其中 3018 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
