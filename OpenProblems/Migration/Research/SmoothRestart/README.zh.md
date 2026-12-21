# 把起点移到正时间，保留同一条线和精确能量极限

给定一条正则闭曲线族 $F(t,x)$，原起点为 $0$，观测时刻为 $R>0$。保持末端 $F(R,\cdot)$ 不动。设初始曲线无自交，方向 $v$、分隔线 $h=r$ 和余量 $a>0$ 满足

$$
 \max h(F(0))< r,\qquad r+B L(F(0))+a < \min h(F(R)).
$$

[`Gap.Window.open_both`](../../Migration/Carrier/WindowOpenness.lean)证明，即使两端同时变化，只要初始侧位置与一阶空间导数、终止侧位置都联合连续，这两个严格不等式和初始无自交性就在原参数的一个邻域内保持。方向、直线与余量均不需要改变。

## 在任意短的时间内取得光滑初值

[`Gap.Slab`](../../Migration/Carrier/TimeSlab.lean)要求时间区间上联合 $C^2$，每条切片是正则闭曲线，正时间内部的切片光滑。[端点处空间求导](../../Migration/Carrier/SpatialTrace.lean)使用闭时间带上的导数。只让空间参数变化，就能从这个导数取出通常的空间导数，无需把曲线流光滑延拓到负时间。

由[弯曲能量连续性](../../Migration/Carrier/BendingContinuity.lean)，给定任意 $\varepsilon>0$，[所有充分早的正时间](../../Migration/Carrier/InteriorStart.lean) $s$ 都满足

$$
 s<\varepsilon,\quad
 |L(F(s))-L(F(0))|<\varepsilon,\quad
 |E(F(s))-E(F(0))|<\varepsilon .
$$

同时 $F(s)$ 光滑、无自交，原来的分隔线和余量仍然有效。

## 对整列曲线的结论

对第 $n$ 条曲线取 $\varepsilon_n=1/(n+1)$。[`Gap.restart_limits`](../../Migration/Carrier/RestartLimits.lean)允许每条曲线取自己的重启时刻 $s_n$，无需全体曲线共用一个时间连续模。若初始长度趋于 $L$ 而 $E(F_n(0))/n^2\to K>0$，则

$$
 s_n\to0,\qquad L(F_n(s_n))\to L,\qquad E(F_n(s_n))/n^2\to K .
$$

特别地，对所有充分大的 $n$，重启时的能量大于原初始能量的一半。

[`Gap.smooth_selection`](../../Migration/Carrier/SmoothSelection.lean)把这个结论接到[两端的几何估计](../GapTransfer/README.zh.md)和[初始能量的精确系数](../InitialScaling/README.zh.md)。假设给定正则曲线族、初始位置及前两阶导数估计、终止图像的单向误差和参考曲线之间的严格不等式，定理同时给出重启时刻、共同分隔线和两个极限。构造满足这些条件的非线性演化仍是独立的分析任务。

## 接续证明

[自由流的缩放与指定长度](../FreeScaling/README.zh.md)从原有运动学定义证明四次时间缩放与间隔倍数不变。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.SmoothRestartAudit`。本组 11 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 143 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/SmoothRestartAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier` 中 1492 个声明，其中 1130 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
