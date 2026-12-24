# 低频构造保留一次时间导数

[`Input.continuous`、`Peak.profile` 与 `slow_sweep`](../../Migration/Carrier/LowHeight/SlowSpectrum.lean) 把[周期高度方程](../PeriodicSolver/README.zh.md)用于连续频谱，并用一个额外权重控制时变乘法后的全部输出频率。

## 无需连续地选取复平方根

比较输入频率 $\eta,\xi$ 的两个周期解。其差在频率 $\eta$ 的方程中只多出 $(\omega(\xi)-\omega(\eta))y_\xi$。因此，由上一节的有界源估计得到
$$
 \|y_\eta-y_\xi\|_\infty,\ \|z_\eta-z_\xi\|_\infty
 \le132\left(\|f_\eta-f_\xi\|_\infty+|\eta-\xi|\|y_\xi\|_\infty\right).
$$
结合一个周期上的紧致性，解及其斜率对频率和角度联合连续。单峰估计还给出任意非负包络 $X$ 下的高度权重 $X/\mu$ 和斜率权重 $X$。

## 一个权重控制全部频移

令 $F=n^{0.74}$、$D=n^{0.48}$，取
$$
 b(\xi)=1+|\xi|/F,\qquad X_\ell(\xi)=\mu(\xi)^\ell E_k(\xi)/b(\xi).
$$
在原低频窗口 $|\xi|\le2F$ 上，增加这个要求只付出因子 $3$。在全部频率上都有
$$
 1+|\xi|\le F b(\xi),\qquad b(\eta+\zeta)\le(1+|\zeta|/D)b(\eta).
$$
第二个不等式把额外权重归入已有的[频移矩](../WeightedShift/README.zh.md)。当 $k\ge2$、$J\ge k+49$、$\ell=0,1,2$ 时，时变合成保持 $X_\ell$，显式代价见 `transfer`。第一个不等式随即给出一次时间微分的 $F$ 因子。重复应用时不必重新划分频谱尾部。

## 接续证明

[保留时间矩的线性乘法](../LinearMultipliers/README.zh.md)证明复线性、带权上界和逆变换的乘法恒等式。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.LowHeight.SlowSpectrumAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 177 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/LowHeight/SlowSpectrumAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.LowHeight` 中 97 个声明，其中 72 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
