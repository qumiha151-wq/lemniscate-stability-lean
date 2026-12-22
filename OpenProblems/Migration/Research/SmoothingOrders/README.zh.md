# 中心输入与可逆频率权重

[`low_high`](../../Migration/Carrier/Center/CentralInput.lean) 给出中心和非中心输入的精确分解。固定 $0<\eta\le 1/2$。非中心部分已经由[长周期近似右逆](../HighInverse/README.zh.md)处理。中心部分在相位零展开，

$$
f^{\rm c}_{m,l}=\mathbf 1_{|m/N|<\eta} f_{m+Nl}.
$$

慢频率不加权、快频率加 $j$ 阶权重时，[中心输入范数](../../Migration/Carrier/Center/CentralNorm.lean)至多为原来的 $2^j$ 倍。

## 用一个权重代替两次截断

令 $R=\lfloor\eta N\rfloor$。在[充分大的周期](../../Migration/Carrier/Center/CentralScales.lean)上有 $R>0$ 和 $1/R\le\eta$。取 $w_R(m)=1+|m|/R$。先对中心输入乘以 $w_R(m)^K$，再对解乘以 $d_m=w_R(m)^{-K}$。

* [输入有界](../../Migration/Carrier/Center/CentralRescaling.lean)。中心输入上 $w_R(m)\le 2$，所以所付的额外常数至多为 $2^K$。两次操作彼此互逆。
* [多出的空间导数](../../Migration/Carrier/Center/SmoothingOrders.lean)。若 $j+s\le K$，则 $w_N(m)^j|m/N|^s d_m\le\eta^s$。相位差估计里的 $|m/N|(1+|m/N|)^3$ 也可以用掉四阶权重，留下 $\eta$。
* [与卷积交换](../../Migration/Carrier/Center/TaperChange.lean)。若 $j\le K$，则
  $$w_N(n)^j |d_m-d_n|\le K\eta(1+|n-m|)^K.$$
  因此只需控制乘子系数的第 $K$ 阶矩。

这些估计包括全部慢频率。这里给出的是权重方法本身，解方程时还要分别验证乘子、平移投影和宏观方程的条件。

## 接续证明

[中心微观方程只有两项误差](../CentralResidual/README.zh.md)在实际微分和变系数乘法中分别估计去权重的误差。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Center.SmoothingOrdersAudit`。本组 11 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 264 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Center/SmoothingOrdersAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Center` 中 60 个声明，其中 49 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
