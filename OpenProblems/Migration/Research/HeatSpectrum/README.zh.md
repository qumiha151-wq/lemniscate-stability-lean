# 热模态的统一衰减与反演

[`multiplier_bound`、`decay` 和 `recover`](../../Migration/Carrier/HeatFourier/HeatSpectrum.lean) 对[精确变换](../HeatMultiplier/README.zh.md)给出频率逐点估计。设 $S_N(x)=1+|x|/N^2$，$E_K(\xi)=1/((1+|\xi|)S_N(\xi)^K)$。对 $r\ge1$、$0\le\alpha\le1/2$ 和 $j+K\le J$，有
$$
 (r+|\xi|)S_N(\xi)^K|\sigma_j(\xi)|
 \le C_J r^j S_N(r)^K.
$$
因此 $r\le N^2$ 时，只需 $C_J 2^K r^j E_K(\xi)$。高于这个范围的热模态也有明确的权重。

先用实部和虚部分别控制每个分母，得到 $|s|r+|\xi|\le 3|sr-\alpha-i\xi|$。再把 $S_N(\xi)$ 拆成两项，通过移频等式逐次将 $|\xi|$ 换成一次时间求导。这个归纳无需在时间轴上另行挑分割点。

若 $j<J$，频谱连续、绝对可积，按角频率约定反演得到每个实数时刻的原函数，包括拼接处 $t=0$。

## 接续证明

[热模态的绝对叠加与函数值反演](../Superposition/README.zh.md)证明可数求和与时间反演交换，并给出任意紧角域上的 Bochner 积分。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.HeatFourier.HeatSpectrumAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 15 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/HeatFourier/HeatSpectrumAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.HeatFourier` 中 48 个声明，其中 41 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
