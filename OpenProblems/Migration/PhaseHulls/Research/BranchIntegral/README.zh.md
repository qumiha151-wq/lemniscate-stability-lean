# 用原曲线上的积分检测支撑值

[原稿第 5 节](../../../Research/PhaseHulls/StrictPhaseHulls.md) · [光滑截断](../../PhaseHullFlow/BranchDetector.lean) · [分支积分](../../PhaseHullFlow/BranchIntegral.lean)

在正应力环带上，取 $\chi(u)$ 在 $u^2\le c/4$ 时等于一，在 $u^2\ge c/2$ 时等于零。再取一个光滑函数 $\sigma$，在 $|p|>c/4$ 时等于 $\operatorname{sign}(p)$。记 $H=\chi(u)\sigma(p)$，则 $Hp=\chi(u)|p|$。凡是分支的符号可能改变的地方，$\chi$ 在邻域中恒为零。`mark_chain` 和 `markU_chain` 由此给出只需对 $u$ 求导的两条链式法则。

以 $X$ 表示任一单位方向的投影，对非负光滑函数 $F$ 考虑
$$
E_F=\int F(X)\mu\,d\sigma,\qquad J_F=\int F(X)Hp\,d\sigma.
$$
这里积分号中的 $d\sigma$ 表示归一化弧长。令 $G(u)=\int_0^u\chi(v)\,dv$。对 $F(X)G(u)p$ 的空间导数作周期积分，利用 $\epsilon Dp=\epsilon f-u^3/2$ 消去高次项。

`MigrationGeometry.PhaseHulls.area_charge` 给出
$$
\frac12(c/4)^4 E_F
\ \le\ (1+K_*)\big[(1+K_*)J_F+\epsilon\int G(u)(F'(X)T p+F(X)f)\,d\sigma\big].
$$
$K_*$ 是既有 `Sample.Bounds` 中的统一上界。这个估计用于从具有小 $\epsilon\int |f|$ 的切片传递支撑信息。这里只使用空间恒等式，不对其他切片加小力条件。

## 复核

在 [PhaseHulls](../../lakefile.lean) 运行 `lake build PhaseHullFlow.BranchIntegralAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 381 个模块，未变动的依赖按哈希复用。[公理检查](../../PhaseHullFlow/BranchIntegralAudit.lean)覆盖本次导入的 `MigrationGeometry.PhaseHulls` 中 303 个声明，其中 238 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
