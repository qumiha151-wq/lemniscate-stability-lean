# 长周期上的双相位展开与时间积分

[`Family.localized`](../../Migration/Carrier/Release/LocalizedExpansion.lean) 是把[单周期解](../PrescribedExit/README.zh.md)放入长周期曲线所需的估计。设 $F(p,y,x)$ 关于紧参数集 $K$ 和两个空间变量联合光滑，分别以 $2\pi$ 为周期。对任意 $p:[a,b]\to K$ 的连续路径、$a\le b\le0$ 以及正整数 $N$，考察

$$
f(t,x)=d\,F(p(t),x/N,x)(1-t)^{-2}.
$$

对任意固定阶 $j$，长周期绝对傅里叶和的时间上确界范数和时间积分范数都至多 $C_j|d|$。常数不依赖 $a,b,N$ 或路径，两个范数都先对每个系数取时间范数再求和。

## 为什么不会多出周期数因子

- [`Family.coeff_decay`](../../Migration/Carrier/Release/CompactCells.lean) 在快慢两个指标上分别取得任意阶衰减，常数对紧集上的参数一致。
- [`Family.uniform`](../../Migration/Carrier/Release/PathExpansion.lean) 在绕线 $y=x/N$ 上把相同的物理频率合并。权重 $1+|q/N|$ 由两个原始权重的乘积控制。
- `window_bound` 将 $z=(1-t)^{-1}$ 作为压缩时间。由于 $z'=z^2$ 且 $0<z\le1$，$z^2$ 的上确界和积分都至多为 $1$。

应用到式（12.4）时，仍需从实际位移和方程误差中分别提出振幅、压缩时间以及 $1/N$ 的因子。

## 接续证明

[长周期曲线上的实际离开项](../ReleaseBounds/README.zh.md)验证式（12.3）的位移及其空间、时间导数，得到式（12.4）的第一组估计。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Release.LocalizedExpansionAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 593 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Release/LocalizedExpansionAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Release` 中 59 个声明，其中 40 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
