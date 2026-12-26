# 相位的一致极限与四个参数

[`Radial.parameter_limits`](../../SolitonClassification/NearMinimum/FourLimits.lean) · [唯一的半相位点](../../SolitonClassification/NearMinimum/SharedPhase.lean) · [分类索引](../NearMinimum/README.zh.md)

这里完成[分类研究稿第 1 节](../HighStress/NearMinimumClassification.md)的相位极限和式（4）。记 $P$ 为振子周期，$n$ 为[振荡弧的实际拐点数](../CountedWave/README.zh.md)，$\Phi=nP/2$。

## 从首次截面开始积分

两端分别取首次截面的实际距离 $R_j$，使用 $\tau=(s-R_j)/R_j$。令

$$
  \mathcal B(t)=\int_0^t\sqrt{(2u-\gamma u^2)/3}\,du,\qquad
  \mathcal B_*=\mathcal B(1/\gamma).
$$

[`Radial.Selected.uniform`](../../SolitonClassification/NearMinimum/WaveMass.lean) 证明对每个 $0<T<2/\gamma$，$\phi_j/(DA)^2$ 在 $[0,T]$ 上一致收敛到 $\mathcal B$。

关键是[过渡层应力下界](../../SolitonClassification/NearMinimum/FrequencyLimit.lean)。用内层尺度看，应力在小截面和峰值之间有统一正下界。由此直接估计时钟中的外力项，得到包含起点的速度极限。这个下界可以依赖于截面高度。

## 计数决定尺度

两端的相位和精确等于 $\Phi$，所以 $n\to\infty$ 且 $\Phi/(DA)^2\to 2\mathcal B_*$。设

$$
 R_*=\sqrt{\Phi/(2\mathcal B_*)},\qquad \delta_*=R_*^{-2/3},\qquad
 M_*=\frac{\pi}{4D}.
$$

于是 $R_* /(DA)\to1$，并且

$$
 (R_+/R_*,R_-/R_*,k(x),b/\delta_*)\to
 (1,1,0,-(\sigma_++\sigma_-)C_{\rm f}/(2M_*)).
$$

这里 $x$ 是径向回程的标记点。`Radial.CutPair.parameters` 在同一条子序列上证明四个量的联合收敛。

## 唯一的半相位点

`Radial.CutPair.global_midpoint` 证明整条振荡弧上恰有一点使两端相位同时等于 $\Phi/2$。先利用相位极限排除中段以外的点，再用中段的严格单调性证明唯一性。`Radial.CutPair.meeting_scales` 证明两侧各自的实际时间 $\tau$ 都趋于 $1/\gamma$。

本节确定了所有候选解必须满足的极限。候选解之间的唯一性还需要相同整数标号下的比较。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.NearMinimum.SharedPhaseAudit`。本组 5 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1599 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/NearMinimum/SharedPhaseAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.NearMinimum` 中 530 个声明，其中 407 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
