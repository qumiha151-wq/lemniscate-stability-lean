# 热模态的精确傅里叶变换

[`explicit` 和 `advance_power`](../../Migration/Carrier/HeatFourier/HeatMultiplier.lean) 处理式（4.9）和（4.10）共同使用的单个热模态。先去掉不衰减的谐波。对衰减率 $r\ge1$，用[同一组反射系数](../PositiveReflection/README.zh.md)将 $e^{rt}$ 从过去延拓到整条实轴，记作 $F_r$。令
$$
 z=\alpha+i\xi,\qquad 0\le\alpha\le \tfrac12,\qquad
 \sigma_j(\xi)=\int_{\mathbb R}e^{-zt}F_r^{(j)}(t)\,dt .
$$
设反射节点为 $s_i=-(i+1)$，系数为 $c_i$。分别在两个半轴上对指数积分，得到
$$
 \sigma_j(\xi)=\frac{r^j}{r-z}-
 \sum_{i=0}^J c_i\frac{(s_i r)^j}{s_i r-z}.
$$
两边的积分均绝对收敛。对于 $j+k\le J$，匹配条件消去了零时刻的边界项，因而有 $z^k\sigma_j=\sigma_{j+k}$。这里先对延拓求导再乘权，移频因子中保留了 $\alpha$。

## 接续证明

[热模态的统一衰减与反演](../HeatSpectrum/README.zh.md)给出分母下界、任意阶加权衰减以及整条时间轴上的绝对反演。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.HeatFourier.HeatMultiplierAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 14 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/HeatFourier/HeatMultiplierAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.HeatFourier` 中 30 个声明，其中 24 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
