# 反向角度方程的一步解

[原稿第 3.1 节](../../../Research/PhaseHulls/StrictPhaseHulls.md) · [一阶周期方程](../../PhaseHullFlow/PeriodicFilters.lean) · [角度与通量](../../PhaseHullFlow/AngularStep.lean)

为将初始角度的估计传到更早的物理时刻，沿反向时间取长度 $\delta>0$ 的一步。给定一步开始时的角度 $f$ 和连续的 $0<\alpha\le A\le\Lambda$，`Angular.Medium.solve` 构造结束时的角度 $g$ 和周期通量 $q$，满足
$$
g-f=\delta q',\qquad g'=q/A,\qquad g(P)-g(0)=f(P)-f(0).
$$
空间变量仍是连续变量。

令 $c=1/\sqrt{\delta\alpha}$。先后解两个一阶周期方程，导数分别为 $c(F-w)$ 和 $-c(w-q)$。两个算子在一致范数下都不扩大距离。取 $F=\alpha f'+(1-\alpha/A)q$，依赖 $q$ 的部分给出严格压缩。由不动点得到通量后，令 $g=f+\delta c(q-w)$。这里不需要求空间系数的导数。

`Angular.Medium.energy` 从周期分部积分推出
$$
\int A|g'|^2+\frac{2}{\delta}\int|g-f|^2\le \int A|f'|^2.
$$
在同一个系数下相邻步的能量项可以相消。这里核验的是单步存在性和估计，尚未把角度估计传给实际相位的单位方向。

## 复核

在 [PhaseHulls](../../lakefile.lean) 运行 `lake build PhaseHullFlow.AngularStepAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 396 个模块，未变动的依赖按哈希复用。[公理检查](../../PhaseHullFlow/AngularStepAudit.lean)覆盖本次导入的 `MigrationGeometry.PhaseHulls` 中 679 个声明，其中 513 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
