# 固定慢变量后得到的雅可比算子

[`Vertical.normalized_variation`](../../Migration/Carrier/FrozenDifferential.lean)验证第 10 节 (10.5) 的冻结主项，直接使用[第 8 节的 `Jet.J`](../../Migration/Carrier/NormalJet.lean)。

## 原始几何方程的变化

设 $z\ne 0$ 为固定复数，$X=zX_0$ 是旋转、伸缩后的平稳波。法向扰动取 $H=zN_0V$。记 $X_s=X+sH$，$N_s$ 为该曲线的实际单位法向量。对空间光滑且在考察点有时间导数的 $V$，

$$
 \left.\frac{d}{ds}\right|_0
 \frac{\partial_\tau X_s\cdot N_s+F(X_s)}{|z|}
 =V_\tau+\frac{1}{|z|^4}\mathcal J V .
$$

这里 $\mathcal J V=V''''+\frac52(k^2V')'+(3(k')^2-k^4/2)V$。每个系数和符号都来自求导。

## 推导

先把方程乘以 $|X_x|^3$。在正则处，乘法保持零点。取 $W=X_x\overline{T_0}$，则加权方程是[五个复数](../../Migration/Carrier/FieldLaw.lean) $W,W',W'',W''',X_\tau$ 的光滑实函数。它们在[位置变化下都是仿射函数](../../Migration/Carrier/FieldPaths.lean)，故能直接对[实际加权方程求导](../../Migration/Carrier/WeightedDifferential.lean)。

在冻结波，五个量为 $(z,0,0,0,0)$。方向 $(h,j,b,c,w)$ 的[微分](../../Migration/Carrier/FrozenLaw.lean)为

$$
 N_0\cdot(z\bar z^2w-3C\overline{j/z})
 +\operatorname{Im}(c/z)-k\operatorname{Re}(b/z).
$$

第一分量 $h$ 没有单独出现。对法向扰动，$h/z=-kV+iV'$。[再求三次空间导数](../../Migration/Carrier/NormalRatios.lean)并代入，得到[加权结果](../../Migration/Carrier/NormalJacobi.lean) $|z|^4 V_\tau+\mathcal J V$。平稳波的法向误差为零，因此对速度权重求导的项为零，可以恢复原来的归一化公式。

这给出冻结算子的几何来源。慢变量随位置变化时的附加项还需估计。

## 接续证明

[完整线性算子的一致差值估计](../OperatorEstimate/README.zh.md)控制变系数与冻结算子的差。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.FrozenVariationAudit`。本组 11 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 89 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/FrozenVariationAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Modulation` 中 629 个声明，其中 477 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
