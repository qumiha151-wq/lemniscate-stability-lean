# 所有闭合周期的能量上界

[实际曲线的定理](../../SolitonClassification/Limits/AllPeriods.lean) · [椭圆积分公式](../../SolitonClassification/Limits/EllipseMoments.lean) · [直径型估计](../Deficit/README.zh.md) · [核验记录](verification.json)

设 $l=L/A$，$e=E/A^3$，其中 $E=\tfrac12\int k^2\,ds$，$A^2$ 是最大应力。用[极限定理](../Limits/README.zh.md)的常数，记

$$
l_0=2(1/\omega+D),\qquad E_0=4D/3,\qquad
b(l)=\frac{l-l_0}{(1-\gamma)(2/\omega)}.
$$

对任意 $\varepsilon>0$，最大应力充分大后，**所有闭合周期**都满足

$$
E_0-\varepsilon < e < E_0\big(1+b(l)^3\big)+\varepsilon.
$$

左侧是[能量下界](../Bending/README.zh.md)，右侧是 `energy_ceiling`。两侧都允许任意转数和多重覆盖。对每条有限应力曲线还有 $e\le l$，在很长的周期上更有用。这里没有给出误差与应力阈值之间的有效数值关系。

## 椭圆的精确公式

沿取极限的序列，设 $l$ 趋于有限的 $\lambda$，且极限为椭圆。令 $r=|Y(0)|/D$ 是短轴与长轴之比，允许 $r=1$。定义

$$
u_r(x)=\sqrt{\cos^2x+r^2\sin^2x},\qquad I_j(r)=\int_0^{2\pi}u_r(x)^j\,dx .
$$

闭合性给出[正整数圈数](../../SolitonClassification/Limits/EllipseTurns.lean) $q$。由[角度换元](../../SolitonClassification/Limits/AngularIntegrals.lean)得到

$$
\lambda=\frac q\omega I_1(r),\qquad
\int_0^\lambda\sqrt{|W(t)|}\,dt=\frac{q\pi}{\omega}(1+r^2),\qquad
\lim e=\frac{q\gamma}{\omega}I_3(r).
$$

因此 $\lambda\ge 4q/\omega$，且 $\lim e\ge 2q E_0$。

## 为什么直径型上界也覆盖椭圆

当 $r=0$ 时 $u_0=|\cos x|$，[直接积分](../../SolitonClassification/Limits/FlatIntegrals.lean)给出 $I_1(0)=4$ 和 $I_3(0)=8/3$。因为 $0\le u_0\le u_r\le1$，逐点利用 $u_r^3-u_0^3\le3(u_r-u_0)$。这给出[线性估计](../../SolitonClassification/Limits/EllipticCost.lean)

$$
\lim e\le 2E_0+3\gamma(\lambda-4/\omega).
$$

四次振子满足 $(MV)'=1-3M^4$。对周期取平均并利用 $M^4\le M^2$，得到[速率下界](../../SolitonClassification/Limits/SpeedFloor.lean) $\gamma\ge1/3$。在 $\lambda=4/\omega$ 时，上面的直线和三次方上界相交。由速率下界，三次方上界从该点起的斜率始终不小于直线斜率，故[统一上界成立](../../SolitonClassification/Limits/UnifiedExcess.lean)。

直径型极限已由[回程估计](../../SolitonClassification/Limits/MassExcess.lean)处理。最后，三次方上界最终大于 $l$，而 $e\le l$。所以任何违反结论的序列都有有界的归一化长度，取收敛子列即可，整个证明无需预设长度上限。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Limits.AllPeriodsAudit`。本轮 11 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 312 个模块，已有依赖按哈希复用。[公理检查](../../SolitonClassification/Limits/AllPeriodsAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits` 中 871 个声明，其中 685 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
