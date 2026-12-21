# 对位置作一次显式向量修正

[`Modulation.quadratic`](../../Migration/Carrier/QuadraticDefect.lean)用[上一组的逐点恒等式](../ForceIdentity/README.zh.md)核验第 10 节第一修正的另一种构造。这里在平面上直接修正位置，允许修正带有切向分量。整个一阶误差逐点消失。

## 取两次周期原函数

记平稳波的切向量为 $T_0$，平均推进量为 $b>0$。取 $P'=T_0-b$，将 $P$ 的均值调为零。于是 $Q(x)=\int_0^x P(s)\,ds$ 也是[光滑周期函数](../../Migration/Carrier/WavePrimitive.lean)。取 $e=1/n$、$a=ex$、$t=(3C/b)e^2\tau$，设 $Z=Y_a$。令

$$
 X(x,\tau)=\frac{b}{e}Y(a,t)+P(x)Z(a,t)-eQ(x)Z_a(a,t).
$$

对 $x$ 求导，原有的 $ePZ_a$ 和新增的 $-eQ' Z_a$ 互相抵消，[精确得到](../../Migration/Carrier/VectorCorrector.lean)

$$
 X_x=ZT_0-e^2 Q Z_{aa}=\widetilde Z T_0,\qquad
 \widetilde Z=Z-e^2Q\overline{T_0} Z_{aa}.
$$

## 误差中的二次因子

[时间导数](../../Migration/Carrier/CorrectedMotion.lean)为 $3CeY_t+e^2(3C/b)(PZ_t-eQZ_{at})$。[空间导数](../../Migration/Carrier/ModulatedJet.lean)中 $\widetilde Z_x=eZ_a+e^2g$，再求一阶和二阶导数也都带有 $e^2$ 因子。[商的差](../../Migration/Carrier/SlowDifferences.lean)和[非线性余项](../../Migration/Carrier/SlowRemainder.lean)保留这些因子，展开时不用除以 $e$。

在 $Z,\widetilde Z$ 均非零的点，若 $Y_t=\overline{Z_a}/(Z\bar Z^3)$，就有[精确等式](../../Migration/Carrier/ScaledDefect.lean)

$$
 \frac{X_\tau\cdot N+F}{|Z|}=e^2\,\mathcal R(e,x,a,t).
$$

$\mathcal R$ 是 `error` 中给出的显式函数。这一步省去了求解一阶修正的周期雅可比方程。把近似曲线变成精确的长时间轨道仍需后续分析。

## 接续证明

[第一修正的光滑误差界](../SmoothRemainder/README.zh.md)给出所有混合导数共用的步长范围。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.FirstCorrectionAudit`。本组 11 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 28 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/FirstCorrectionAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Modulation` 中 273 个声明，其中 203 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
