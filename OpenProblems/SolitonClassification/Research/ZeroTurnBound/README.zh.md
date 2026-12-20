# 零转角下的应力上界

存在统一常数 $C>0$，对任意具有非常数曲率、总转角为零的周期相似支撑，有

$$
\left(\min|S|\right)^3\le C a\max|S|,
\qquad S=(k^2/2)T+k_sN .
$$

$a>0$ 是膨胀系数。允许有旋转，不要求镜面对称，也不要求应力事先足够大。公式在任意尺度下成立。特别是当 $a=1$、$\max|S|=A^2$ 时，$\min|S|=O(A^{2/3})$。

## 定理入口

- [`invariant_zero`](../../SolitonClassification/Gap/InvariantMinimum.lean) 对一般周期支撑成立。只需曲率及支撑数据重复，位置可以不闭合。
- [`zero_turn_stress`](../../SolitonClassification/Gap/ZeroTurnStress.lean) 直接接受弧长参数下的闭曲线、相似方程和总转角为零的假设，允许方程带平移项。
- [`zero_winding`](../../SolitonClassification/Gap/PhysicalZero.lean) 使用仓库中的归一化闭合轮廓。

## 原因

设 $H$ 为归一化最大应力，$m$ 为最小与最大应力的比值。若 $H^2m^3$ 可以任意大，就有 $\varepsilon/\nu^3\to0$，其中 $\varepsilon=1/H$，$\nu=\sqrt m$。这一步无需假定 $m\to0$。

[统一定向](../../SolitonClassification/Gap/UniformDirection.lean)和[周期最大值法](../SignedRatioLaw/README.zh.md)给出校正后的法向分量不变号。[相对误差](../../SolitonClassification/Gap/RelativeAngle.lean)保证校正角的导数具有固定的严格符号。[`Directed.nonzero`](../../SolitonClassification/Gap/AngularClock.lean) 结合精确的角增量，推出总转角非零，矛盾。

[缩放公式](../../SolitonClassification/Gap/SupportScale.lean)表明总转角保持不变，应力随空间尺度的平方反比变化，恢复 $a$ 后就得到开头的不等式。

这个结论解决了应力间隙问题的零转角情形。非零的整半圈转角还需要二阶漂移。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Gap.ZeroTurnBoundAudit`。本组 10 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1694 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Gap/ZeroTurnBoundAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Selected.Gap` 中 601 个声明，其中 462 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
