# 周期高斯检验

[显式半径原稿](../../../Research/PhaseHulls/ExplicitPhaseRadius.md) · [时间余项](../../PhaseHullFlow/GaussianError.lean) · [有限求和](../../PhaseHullFlow/GaussianSums.lean) · [极限](../../PhaseHullFlow/GaussianPairing.lean)

设 $W(t,x)=t^{-\nu}\exp(-\gamma x^2/t)$。记 $I(t,c,f)$ 为 $W(t,\cdot-c)$ 的周期和与 $|f'|$ 的配对。对隐式角度步 $g-f=\delta q'$、$q=A g'$，`Angular.propagation` 给出
$$
I(t,c,g)\le I(t+\delta,c,f)+\delta^2 E\int_0^P|g'|,
\qquad 0<b\le t<t+\delta\le T.
$$
这里 $E$ 由 `Angular.errBound` 明确定义，与步数和中心无关。$b$ 是检验的时间下界，与原稿中的振子均值无关。

1. `Angular.Rates.backward` 用时间二阶导数的高斯上界控制余项。条件 $4\Lambda\gamma\le1$ 和 $\nu\le 2\alpha\gamma$ 使一阶项具有所需符号。
2. `Angular.ims_bell_mass` 和 `Angular.ims_bound` 分别控制对称有限和的积分和一致上界。`Angular.seams` 将两端的差化成最远的两个像，函数值和一阶导数的差均趋于零。
3. 将有限和代入[加权变差估计](../AngularVariation/README.zh.md)，用 $|q|=A|g'|$ 消去曲率项，再用单调有界性取极限。

## 复核

在 [PhaseHulls](../../lakefile.lean) 运行 `lake build PhaseHullFlow.GaussianPairingAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 400 个模块，未变动的依赖按哈希复用。[公理检查](../../PhaseHullFlow/GaussianPairingAudit.lean)覆盖本次导入的 `MigrationGeometry.PhaseHulls` 中 804 个声明，其中 606 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
