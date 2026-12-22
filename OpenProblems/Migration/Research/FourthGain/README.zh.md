# 单个频率的两种时间范数与四阶增益

[`Rate.time_estimates`](../../Migration/Carrier/Evolution/TimeEstimates.lean) 对第 $m$ 个慢傅里叶系数的积分算子 $T_m$ 同时证明三个估计。它们对[时间核](../Propagator/README.zh.md)和终点速率乘时间核都成立。设 $f$ 连续，速率 $c\ge 2d>0$，整个慢时钟位于给定紧区间内。若 $\nu\ge0$ 就从左端积分，否则从右端积分。

$$
\|T_m f\|_\infty\le M_m\|f\|_1,\qquad
d|\nu|\ \|T_m f\|_p\le M_m\|f\|_p\quad(p=1,\infty).
$$

对于每个自然数 $k$，可预先选取同一个非负序列使 $\sum_m(1+|m|)^k M_m<\infty$。它与时间长度、时钟速率和 $\nu$ 无关。另见[核的统一界](../../Migration/Carrier/Evolution/KernelEnvelope.lean)。

## 一个标量方程给出积分估计

以 $e^{-d\nu(t-s)}|f(s)|$ 作同方向的积分得到 $y(t)$。它满足[标量比较方程](../../Migration/Carrier/Evolution/SignedComparison.lean)

$$
y'=|f|-d\nu y,\qquad \nu y=|\nu||y|.
$$

两个方向上都有 $y(b)\ge y(a)$。因此直接积分就有 $d|\nu|\int|y|\le\int |f|$。详见[积分界](../../Migration/Carrier/Evolution/TimeGain.lean)和[上确界](../../Migration/Carrier/Evolution/SupGain.lean)。

在 $|\nu|\ge\delta>0$ 时，[`TimeEstimates.fourth`](../../Migration/Carrier/Evolution/FourthGain.lean) 将 $|\nu|$ 增益换成 $(1+|\nu|^{1/4})^4$。这里先对连续输入验证两个范数。一般 $L^1$ 输入和所有频率的合成还须另证。

## 接续证明

[一般时间输入的共同解算子](../CommonBounds/README.zh.md)通过稠密延拓保存三类估计和积分方程。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Evolution.FourthGainAudit`。本组 10 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 120 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Evolution/FourthGainAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Evolution` 中 200 个声明，其中 138 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
