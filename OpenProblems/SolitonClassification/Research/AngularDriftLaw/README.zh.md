# 角参数下的极限圆

沿用[整周期极限](../MomentVariation/README.zh.md)的假设。[选取共同方向](../../SolitonClassification/Gap/SelectDirection.lean)后，带符号的冲量 $wy/\nu$ 趋于常数 $k$，其中 $k^2=3\gamma$。

写 $\Psi,X,Y$ 为校正后的角和两个分量。[取角参数](../../SolitonClassification/Gap/AngularTime.lean) $U=-3\Psi$，令 $A=\nu X$、$B=\nu Y$。在整个周期上一致成立

$$
A^2+B^2-kB=o(1),\qquad
\frac{dA}{dU}=\frac{k-2B}{3}+o(1),\qquad
\frac{dB}{dU}=\frac{2A}{3}+o(1).
$$

[`Aligned.circle`、`uniform_dx`、`uniform_dy`](../../SolitonClassification/Gap/UniformDrift.lean) 的量词覆盖所有实参数点。对每个正误差阈值，最终整条曲线都满足估计。

## 为什么没有遗漏退化点

取任意观测点列，[同时提取](../../SolitonClassification/Gap/CompactObservation.lean) $\sqrt w,\nu/\sqrt w,\sqrt w x,\sqrt w y$ 的极限 $R,Q,P,T$。由[极限恒等式](../../SolitonClassification/Gap/LimitingCircle.lean)，

$$
RQ=0,\qquad T=kQ,\qquad P^2+T^2+3\gamma R^2=k^2.
$$

缩放坐标趋于 $(QP,QT)$。当 $Q=0$ 时它们都趋于零，仍满足圆方程。导数估计使用[相对误差](../../SolitonClassification/Gap/RelativeTime.lean)，无需假设 $Q$ 有正下界。

## 与二阶项的联系

[主项模长](../../SolitonClassification/Gap/PrincipalValue.lean)满足 $|3\gamma R^2+(P+iT)^2|=k^2$。[`Spot.residual`](../../SolitonClassification/Gap/ObservedFlux.lean) 把[圆上的代数公式](../CircleReduction/README.zh.md)用于实际的角导数。它要求输入的复数列趋于上述主项。实际校正能量满足该条件，见[归一化漂移](../MeasuredDrift/README.zh.md)。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Gap.AngularDriftLawAudit`。本组 15 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1721 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Gap/AngularDriftLawAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Selected.Gap` 中 815 个声明，其中 628 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
