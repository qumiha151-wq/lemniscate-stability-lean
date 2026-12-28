# 比较估计在物理时间中的含义

[原稿第 3 节](../../../Research/PhaseHulls/StrictPhaseHulls.md) · [实际切向](../../PhaseHullFlow/PhysicalGradient.lean) · [检验函数](../../PhaseHullFlow/RelativeTest.lean) · [时间等式](../../PhaseHullFlow/RelativeTrace.lean)

`Angular.Relative.Track` 使用已有的物理时间弱方程、切向导数控制和环带上下界。对固定比较角 $g$、参考角 $F$，令 $\eta=(\cos g,\sin g)$、$W=1+2(g-F)^2$，
$$
E(t)=\int_0^P W\big(|V|-\eta\cdot V\big),\qquad V=r\xi.
$$
函数 $W(\xi-\eta)$ 给出关于 $V$ 的支撑平面。`Relative.Lens.tests` 验证该平面的两个分量都可用作弱方程的空间检验。`Relative.Track.trace` 由支撑不等式得到绝对连续代表，并在几乎处处识别导数。这里的时间仍是物理时间。

设 $A$ 为实际扩散系数，$B$ 为比较步的系数，$q=Bg'$。若某一正则时刻上 $|A-B|\le\epsilon$，`Relative.Track.compare` 给出
$$
\int_0^P q'\,\partial_g\big(rW(1-\xi\cdot\eta)\big)-E'(t)
\le C D(t) E(t)+ C_1\epsilon^2 D(t).
$$
其中 $D$ 是物理时间上已知的可积控制量。正负号来自比较角向物理时间的反方向演化。两个常数对比较步的步长和角度导数没有依赖。

## 复核

在 [PhaseHulls](../../lakefile.lean) 运行 `lake build PhaseHullFlow.RelativeTraceAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 410 个模块，未变动的依赖按哈希复用。[公理检查](../../PhaseHullFlow/RelativeTraceAudit.lean)覆盖本次导入的 `MigrationGeometry.PhaseHulls` 中 1152 个声明，其中 837 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
