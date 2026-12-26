# 一圈曲线的共同圆盘

[共同圆盘总表](../../README.zh.md) · [原稿](../../../Research/TurnCenter/TurnCenterProjection.md) · [完整 Lean 定理](../../TurnCenterFlow/OneTurnDisk.lean)

令 $n=\pm1$，用 $B=\int k^2\,ds$、$C=(2\pi n)^{-1}\int X k\,ds$ 和 $R=2\pi/B$。假设光滑闭浸入按纯法向自由弹性流演化，且在时刻 $a\ge0$ 有 $L(a)B(a)\le4\pi^2+12$。那么对每一对 $a\le s\le t$，
$$
 \overline B\left(C(s),\frac{13}{25}R(s)+\frac{R(t)}{100}\right)
 \subseteq \operatorname{conv}X(t).
$$

`Motion.one_turn_disk` 处理初始时刻。`Motion.one_turn_from` 用原曲线的时间平移处理任意起点。这个结论排除了在所述时段内越过直线的整体迁移。

## 证明中的简化

在每条曲线上保留实际弧长周期，记 $\mu=2\pi n/L$，$u=k/\mu-1$，$t_*^2=\langle u^2\rangle$。设 $\phi$ 是 $k-\mu$ 的零均值周期原函数，$m^2=\langle\phi^2\rangle$。把切向量写作 $T=Ae^{i\phi}$，则 $A$ 匀速转一圈。

- [两个首模之外的谱估计](../../TurnCenterFlow/OneTurnFourier.lean)直接对 $\phi$ 和 $u$ 使用同一个 Parseval 不等式。
- [双向展开](../../TurnCenterFlow/PhaseCancellation.lean)用到 $\langle A\rangle=\langle T\rangle=0$。分别把 $T=Ae^{i\phi}$ 和 $A=Te^{-i\phi}$ 展开到一次，得到
$$
 |\langle A\phi\rangle|,\ |\langle T\phi\rangle|\le m^2/2 .
$$
第一个界给出首模估计，推出 $m\le0.52t_*$ 和 $\langle(k_s/\mu^2)^2\rangle^{1/2}\ge1.98t_*$。第二个界控制曲率中心与普通弧长质心的差。
- [支撑估计](../../TurnCenterFlow/CircleSupport.lean)只对周期原函数使用中心化积分和柯西不等式。位置误差在平均曲率尺度下至多为 $1.82m$，中心误差至多为 $m^2/2$。换回原尺度得到 $0.54R$ 的支撑下界。再用[已经核验的位移估计](../../TurnCenterFlow/CenterDrift.lean)得到圆盘包含。

## 复核

在 [TurnCenter](../../lakefile.lean) 运行 `lake build TurnCenterFlow.OneTurnDiskAudit`。本组 5 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 195 个模块，未变动的依赖按哈希复用。[公理检查](../../TurnCenterFlow/OneTurnDiskAudit.lean)覆盖本次导入的 `MigrationGeometry.Flow.TurnCenter.Actual` 中 361 个声明，其中 291 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
