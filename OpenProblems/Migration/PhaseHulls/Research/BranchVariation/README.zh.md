# 原曲线上两个加权积分的时间变化

[共同圆盘第 5 节](../../../Research/PhaseHulls/StrictPhaseHulls.md) · [空间通量](../../PhaseHullFlow/BranchFlux.lean) · [一致估计](../../PhaseHullFlow/BranchBounds.lean) · [实际曲线上的微分恒等式](../../PhaseHullFlow/BranchVariation.lean)

沿用[空间比较](../BranchIntegral/README.zh.md)的 $E_F$ 和 $J_F$。令 $I=\int|f|\,d\sigma$，$d=\int f^2\,d\sigma$。在归一化位置投影有统一界、应力位于正环带、$F$ 光滑且非负时，存在与频率无关的常数 $M_*$，使得
$$
|J_F'|\le M_*(I+\epsilon d), \qquad E_F'\le M_* I.
$$

`Detector.rateJ` 和 `Detector.rateE` 在正的物理时间上给出精确导数。`Detector.Cap.branch` 和 `Detector.Cap.bending` 控制右侧。`Detector.continuous_tests` 在初端使用与 L1 一致的局部光滑延拓。

证明把 $J_F$ 写成沿材料周期的 $\epsilon\int F(X) H\,du$。交换时间与空间导数，利用 $H$ 对 $p$ 的导数在正应力环带上为零。两次空间分部积分把力的导数移到检验函数上，第二次出现的 $\epsilon f$ 和外层的 $f$ 配对，给出 $\epsilon d$。能量积分中保留 $-F(X)f^2$ 的符号。两个总导数项均由周期性精确抵消，因而只需要积分意义的耗散控制。

## 复核

在 [PhaseHulls](../../lakefile.lean) 运行 `lake build PhaseHullFlow.BranchVariationAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 384 个模块，未变动的依赖按哈希复用。[公理检查](../../PhaseHullFlow/BranchVariationAudit.lean)覆盖本次导入的 `MigrationGeometry.PhaseHulls` 中 445 个声明，其中 341 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
