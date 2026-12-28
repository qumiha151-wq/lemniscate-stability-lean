# 用加权积分识别支撑值

[原稿第 5 节](../../../Research/PhaseHulls/StrictPhaseHulls.md) · [时间差估计](../../PhaseHullFlow/ShortSlab.lean) · [支撑值检验](../../PhaseHullFlow/SupportTests.lean)

固定单位向量和高度 $k$，取光滑函数 $F$，使它在投影不超过 $k$ 时为零，超过 $k$ 时严格为正，且 $0\le F\le1$。

- `Detector.Inputs.compare_tests` 从[微分公式](../BranchVariation/README.zh.md)和总能量控制得到，对任意 $r>0$，$J_F$ 的变化量绝对值和 $E_F$ 的增加量都不超过
  $$L\big(rB\Delta t+(r^{-1}+\epsilon)M^2\big).$$
  这里 $\Delta t$ 是物理时间差，$M$ 是流的上界参数，$B,L$ 可在同一收敛子列上统一选取。`Detector.Inputs.from_early` 还给出较早时刻从 $J_F$ 控制 $E_F$ 的空间估计。
- `Detector.read_limit` 把极限能量检验写成质量乘以归一化弯曲坐标上的积分。`Detector.seen` 和 `Detector.hidden` 表明其严格为正当且仅当极限支撑值超过 $k$。`Detector.visible_ct` 给出这个积分对时钟的连续性。
- 若极限支撑值严格低于 $k$，一致收敛使得充分大的每条曲线都落在该半平面内。`Detector.branch_absent` 因而给出 $J_F=0$。这一结论无需假定分支检验本身收敛。

## 复核

在 [PhaseHulls](../../lakefile.lean) 运行 `lake build PhaseHullFlow.SupportTestsAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 386 个模块，未变动的依赖按哈希复用。[公理检查](../../PhaseHullFlow/SupportTestsAudit.lean)覆盖本次导入的 `MigrationGeometry.PhaseHulls` 中 502 个声明，其中 381 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
