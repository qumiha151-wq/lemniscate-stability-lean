# 控制频移矩所需的明确导数阶数

[`Decay.moments` 和 `Decay.integral_moment`](../../Migration/Carrier/TimeSynthesis/WeightedShift.lean) 处理原稿中需要选择足够多次时间导数的地方。写 $D=n^{0.48}$、$P(\zeta)=1+|\zeta|/D$，$E_k$ 是文稿的时间频率包络。设[频移核](../HeatKernels/README.zh.md) $U$ 满足一阶界 $(1+|\zeta|)|U|\le B$，并对每个 $0\le j\le J$ 满足 $|\zeta|^j|U|\le B(Cn^{0.47})^j$，$C\ge1$。

## 一个同时适用的界

只需 $J\ge r+i+k+48$，便有
$$
 P(\zeta)^r|\zeta|^i |U(\zeta)|\le
 D^i\, 2^{r+i+k+1} C^{r+i+k+48} B E_k(\zeta).
$$
在小频移区使用一阶界。在 $|\zeta|\ge D$ 时，$|\zeta|\le (|\zeta|/n^{0.47})^{48}$，由此确定额外的 $48$ 阶。这个充分条件不声称最优。

## 时间导数

对 $i$ 阶频移矩的绝对积分取 $k=1$、$r=0$ 即可。因此一阶时间导数付出的代价至多为常数乘以 $B n^{0.48}\log n$，只需要 $J\ge50$。

## 接续证明

[依赖输入频率的乘子怎样合成](../ExactSuperposition/README.zh.md)证明双重积分绝对可积、输出密度连续，并逐点还原原来的时间合成。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.TimeSynthesis.WeightedShiftAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 158 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/TimeSynthesis/WeightedShiftAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.TimeSynthesis` 中 256 个声明，其中 155 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
