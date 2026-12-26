# 双侧径向方程与角度的能量法

[`Radial.CutPair.radial_problems`](../../SolitonClassification/NearMinimum/BoundaryPair.lean) · [`Core.Mode.no_kernel`](../../SolitonClassification/NearMinimum/AngularKernel.lean) · [分类索引](../NearMinimum/README.zh.md)

## 从实际曲线得到边值问题

[`Passage.radial_system`](../../SolitonClassification/NearMinimum/RadialDynamics.lean) 证明[分类研究稿第 2 节](../HighStress/NearMinimumClassification.md)式（5）。取向外弧长 $s$，$r=(1+s)^{1/3}$，$t=3(r^4-1)/4$，$\nu=r^{-4}$，状态量为 $u=k/r$、$v=k_s/r^2$、$w=F/r^3$、$z=G/r^3$。则

$$
 \dot u=v-\nu u/3,\quad
 \dot v=w-u^3/2-2\nu v/3,\quad
 \dot w=zu-\nu w-b\nu,\quad
 \dot z=\nu(a-z)-uw.
$$

`Radial.CutPair.radial_problems` 在同一个标记点给出式（6）。两侧初始 $z$ 均为零，$u,w$ 反号，$v$ 相同。终端条件为 $u+v+w=\sigma_j q$，其中 $q=3\lambda$，还保留了首次截面条件、整个区间的小量界及冻结极限。

## 线性化问题的一种直接证明

在物理弧长上，直线处的角度变化量满足

$$
 \theta'=k,\qquad k'=v,\qquad v'=F,\qquad F'=sk .
$$

先减去远端角度的极限。令 $E=kv-F\theta+s\theta^2/2$。微分得到

$$
 E'=v^2+\theta^2/2,\qquad
 \left(\frac{E-\epsilon}{s}\right)'=
 \frac{s v^2+\epsilon-(kv-F\theta)}{s^2}.
$$

若 $\theta\to0$ 且 $kv-F\theta\to0$，对任意 $\epsilon>0$，第二个商最终递增而且极限为零。因此 $E\le\epsilon$，再令 $\epsilon\downarrow0$ 得 $E\le0$。这一步无需角度衰减速率。

两侧远端角度一致时，减去同一常数。由中心反向条件，两侧初始能量相加为零，故各自恒为零。于是两个线性化解都平凡。这个结论给出闭合条件中角度一行所需的线性唯一性。

## 总转角的符号

还有 $(kF-v^2/2)'=sk^2$。将它与第一条能量恒等式合用，`Core.Mode.positive_turn` 证明当初始 $k>0$、$v=0$，曲率、导数和法向力均趋于零且角度有极限时，总转角严格为正。这个符号判据不需要计算傅里叶积分。

能量法处理的是极限方程。把两条有限曲线之差传到这一极限，还需要长区间上的一致控制。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.NearMinimum.BoundaryPairAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1602 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/NearMinimum/BoundaryPairAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.NearMinimum` 中 828 个声明，其中 584 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
