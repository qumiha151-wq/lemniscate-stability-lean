# 热模态的任意阶空间频率差分

[`weighted_symbol`](../../Migration/Carrier/SpatialDifference/HeatSymbolDifferences.lean) 给出式（4.9）与（4.10）局部估计共用的乘子界。令
$$
 r_i=(x+2i)^2-1,\qquad f_i=\sigma_0(r_i,\alpha,\xi),\qquad
 \Delta f_i=f_{i+1}-f_i.
$$
当 $x\ge2$、$0\le\alpha\le1/2$、$K\le J$ 时，任意整数 $h\ge0$ 与 $i+j\le h$ 满足
$$
 x^j |\Delta^j f_i|
 \le C_{h,J,K} (1+x^2/N^2)^K E_K(\xi).
$$
这里 $N>0$，$\sigma_0$ 为[已计算的精确变换](../HeatMultiplier/README.zh.md)。常数与起始频率、时间频率、指数权及 $N$ 无关。

## 直接在频率序列上计算

[`Jet.mul` 和 `Jet.inv`](../../Migration/Carrier/SpatialDifference/DifferenceCalculus.lean) 在有限个相邻频率上控制 $x\Delta$ 的迭代。乘法法则和倒数恒等式只需
$$
 \Delta(fg)_i=(\Delta f_i)g_{i+1}+f_i\Delta g_i,\qquad
 \Delta(1/f)_i=-\frac{\Delta f_i}{f_{i+1}f_i}.
$$
对热模态的有理式分母，一条下界控制空间频率的相对变化，另一条保留 $(1+|\xi|)^{-1}$。当 $|\xi|>x^2$ 时，对整个变换先用移频等式，再取差分，便可保留完整的高频权重。这样无需把每一阶的高斯导数分别展开。

## 接续证明

[角向级数的分部求和](../AngularSummation/README.zh.md)证明带端点项的有限与无穷分部求和，并给出实际光滑截断的差分界。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.SpatialDifference.HeatSymbolDifferencesAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 17 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/SpatialDifference/HeatSymbolDifferencesAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.SpatialDifference` 中 109 个声明，其中 91 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
