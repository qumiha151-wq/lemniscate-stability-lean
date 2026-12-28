# 显式半径与初始角度

[显式常数原稿](../../../Research/PhaseHulls/ExplicitPhaseRadius.md) · [高斯配对](../GaussianPairing/README.zh.md) · [振幅估计](../../PhaseHullFlow/AngularModulus.lean) · [常数与角度](../../PhaseHullFlow/RadiusConstants.lean)

`Angular.angle` 从单位方向 $(x,y)$ 构造实值角度。取原点的辐角，积分 $xy'-yx'$，再证明新旧方向的内积恒为一。这给出精确的初始能量
$$
\int_0^P|\theta_0'|^2=\int_0^P(|x'|^2+|y'|^2).
$$

`Angular.sheet_norm` 用高斯有限和的积分与上界估计平方积分。`Angular.initial` 给出初始配对上界 $J e^{-\gamma}$。`Angular.Envelope.next` 证明，只要步长足够小，每步增加量不超过 $\epsilon$ 乘以时间步长。对任意预先固定的正检验尺度下界，这一结论允许进一步细分时间步。

| 原稿 | Lean |
| --- | --- |
| $\lambda,\Lambda$ | `Radius.diffusion` 分别作用于应力下界与上界 |
| $\gamma,\nu$ | `Radius.exponent`、`Radius.power` |
| $H,J$ | `Radius.budget`、`Radius.constantJ` |
| $h,\rho$ | `Radius.radiusScale`、`Radius.commonRadius` |

`Radius.begin_angle` 将低转向能量切片接到比较估计。`Radius.final_scale` 给出比较角度在长度 $2h$ 内的振幅上界 $1+\epsilon e^\gamma h^{2\nu}T_0$。实际方向还需由比较误差趋零识别。

## 复核

在 [PhaseHulls](../../lakefile.lean) 运行 `lake build PhaseHullFlow.RadiusConstantsAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 402 个模块，未变动的依赖按哈希复用。[公理检查](../../PhaseHullFlow/RadiusConstantsAudit.lean)覆盖本次导入的 `MigrationGeometry.PhaseHulls` 中 866 个声明，其中 646 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
