# 平移投影与慢方程的线性化

这里验证第 10 节的 (10.2) 和 (10.7)，采用[显式向量修正](../FirstCorrection/README.zh.md)所对应的提升。保留切向分量后，投影前的主项也有简单公式。

## 先保留未满足方程的情形

记 $Z=Y_a$、$A=Z_a$、$r=|Z|$，令 $\Phi(Z,A)=\bar A/(Z\bar Z^3)$。用 $T_0$ 表示平稳波的单位切向量，$N_0=iT_0$。定义

$$
 g(x)=N_0(x)\cdot\left(3C\,\frac{Y_t-\Phi(Z,A)}{Z}\right).
$$

对任意光滑正则的 $Y$，在修正后的曲线 $X$ 正则处，[`off_equation`](../../Migration/Carrier/OffEquation.lean)精确给出

$$
 |X_x|^3(X_\tau\cdot N+F)=e\,r^4g(x)+e^2R.
$$

因为 $|X_x|=r$ 在 $e=0$ 成立，$g$ 就是归一化误差的一阶系数。$g$ 本身是平移模式，满足慢方程时逐点为零。

## 平均应力

令 $M(u+iv)=(2u+iv)/3$，$M_*(Z)w=rZ\,M(w/Z)$。用[平稳波的积分](../../Migration/Carrier/PhaseMass.lean)计算 $\langle N_0g\rangle$，对[应力通量直接求导](../../Migration/Carrier/FluxDifferential.lean)，得到 [`projected_stress`](../../Migration/Carrier/ProjectedLaw.lean)

$$
 rZ\langle N_0g\rangle=\kappa b M_*(Z)Y_t+\partial_a(CZ/r^3).
$$

平均值为零和 $Y_t=\Phi(Z,A)$ 等价。

## 线性化与实际位置修正

取任意光滑试探函数 $U(t,a)$，令 $Y_s=Y+s(e/b)U$。写 $W(x)=U(t,ex)$。长曲线位置对 $s$ 的导数由[`lifted_d`](../../Migration/Carrier/TranslationLift.lean)给出

$$
 H=W+(P/b)W_x-(Q/b)W_{xx}.
$$

令 $\mathcal L_YU=U_t-D\Phi(Z,A)[U_a,U_{aa}]$。[实微分](../../Migration/Carrier/PhaseDifferential.lean)为

$$
 D\Phi(Z,A)[h,j]=\Phi(Z,j)-\Phi(Z,A)(h/Z+3\overline{h/Z}).
$$

[主系数](../../Migration/Carrier/PhaseSymbol.lean)沿 $Z$ 和 $iZ$ 分别为 $+r^{-4}$ 和 $-r^{-4}$。在满足慢方程的基点，[投影前](../../Migration/Carrier/LiftedMean.lean)有 $\partial_s(eg_s)|_0=N_0\cdot(\kappa e^2\mathcal L_YU/Z)$，故[`test_mean`](../../Migration/Carrier/SlowLinearization.lean)给出

$$
 \left\langle N_0\left.\partial_s(eg_s)\right|_0\right\rangle
 =\kappa e^2 M\left(\frac{\mathcal L_YU}{Z}\right).
$$

这一步计算一阶项的变化。[先投影再求导](../../Migration/Carrier/HeadVariation.lean)也得到同一结果。完整算子尚需控制其余项，尤其是试探函数的高频导数。

## 接续证明

[冻结波的法向线性化](../FrozenVariation/README.zh.md)把原始几何方程的导数与已核验的谱算子相连。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.TranslationProjectionAudit`。本组 12 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 79 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/TranslationProjectionAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Modulation` 中 547 个声明，其中 414 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
