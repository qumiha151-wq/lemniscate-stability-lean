# 每个非中心余数类的一致误差界

[`LongPeriod.noncentral`](../../Migration/Carrier/LongPeriod/Noncentral.lean) 为第 10 节提供了一种简化。直接对每个余数类使用精确相位。这样可以省去稿中非中心部分的分组宽度参数 $d_0$、频率截断以及相应的交换子估计。

## 结论

固定光滑正系数 $c$、阶数 $j$ 和 $\rho>0$。对任意正整数 $N$ 和满足 $|\xi|\le1,\ |e^{2\pi i\xi}-1|\ge\rho$ 的 $\xi=r/N$，给定余数类输入 $f_l$，令 $F_{r+Nl}=f_l$，其余频率处取零。记 $|\,\cdot\,|_{j,p}$ 使用物理权重 $(1+|q/N|)^j$，$\|f\|_{j,p}$ 使用 $(1+|l|)^j$。

[`Pair`](../../Migration/Carrier/LongPeriod/ResiduePair.lean) 给出在积分范数与一致范数中相容的线性解算子，输出 $Y,Z$。时间导数 $Y_\tau=Z$ 按积分恒等式理解。存在与 $N,r$ 及物理时间区间无关的常数 $L,Q,H$，使

$$
|Z|_{j,p}+|Y|_{j+4,p}\le L\|f\|_{j,p},
\qquad
|Z+c\mathcal J_{\rm phys}Y-F|_{j,p}\le \frac QN\|f\|_{j,p},
\qquad
|Y|_{j,\infty}\le H\|f\|_{j,1}.
$$

## 为什么可以直接选相位

1. 把 $f_l$ 放到慢频率零行，所有慢频率权重下的输入范数都一样。用[式 (10.8)](../FrozenInverse/README.zh.md)一次取得 $j+4$ 阶慢频率控制。
2. 保留解产生的全部慢频率。[实际微分的误差](../PhysicalError/README.zh.md)由多出的四阶慢频率权重控制。
3. [慢变量乘法](../../Migration/Carrier/LongPeriod/LineEquation.lean)与限制到长周期曲线的操作交换。把相位误差乘以 $c$，就得到上式的残差。

这里估计的是物理主算子 $Y_\tau+c\mathcal J_{\rm phys}Y$。中心余数类还涉及平移方向和宏观方程。

## 接续证明

[不同余数类怎样合并](../ApproxAssembly/README.zh.md)按每个输入系数只计一次的方式合并估计。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.LongPeriod.NoncentralAudit`。本组 14 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 236 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/LongPeriod/NoncentralAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.LongPeriod` 中 185 个声明，其中 138 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
