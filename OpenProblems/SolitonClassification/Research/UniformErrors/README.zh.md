# 校正方程在最小应力附近的误差

沿用[含旋转项的方程](../DrivenFlow/README.zh.md)，令

$$
h=1+|x|+|y|,\qquad r=\sqrt w,\qquad
e=B\,\varepsilon h/w.
$$

这里 $B$ 是[同一个常数](../../SolitonClassification/Gap/CommonBounds.lean)，对所有轮廓和支撑周期都适用。已有的全局载荷估计给出 $rh\le C$。最小应力比是 $m=\nu^2$，所以

$$
0<e\le BC\,\varepsilon/\nu^3.
$$

在中间尺度上，右端趋于零。这是即使 $w$ 降至 $m$ 时仍然有效的统一控制。[`cap_limit`](../../SolitonClassification/Gap/RateError.lean) 给出对应的极限。

## 误差表

| 量 | 绝对值上界 |
| --- | --- |
| $\bar x-x$ 和 $\bar y-y$ | $eh$ |
| $\bar w-w$ | $ew$ |
| $\bar\psi-\psi$ | $e$ |
| $\bar x'-a\gamma-(x^2-y^2)/3$ 和 $\bar y'-b\gamma-2xy/3$ | $eh^2$ |
| $\bar w'+2wx/3$ | $ewh$ |
| $\bar\psi'+y/3$ | $eh$ |

导数按 $d\sigma=dt/\sqrt w$ 计算。可分别查看[状态量](../../SolitonClassification/Gap/LocalError.lean)与[导数](../../SolitonClassification/Gap/RateError.lean)的证明。次数上界来自[原函数的次数](../../SolitonClassification/Gap/PrimitiveSizes.lean)和[余项的次数](../../SolitonClassification/Gap/ErrorDegrees.lean)，无需估计高阶导数。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Gap.UniformErrorsAudit`。本组 9 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1671 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Gap/UniformErrorsAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Selected.Gap` 中 411 个声明，其中 305 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
