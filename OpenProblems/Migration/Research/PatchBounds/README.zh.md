# 缓变振幅下的一阶修正和混合导数

[`Slow.execute`](../../Migration/Carrier/WaveFlow/SlowPatch.lean) 把[一阶解算子](../SlowEquations/README.zh.md)应用到实际周期解。给定光滑振幅形状 $d_1$、光滑函数 $\beta$ 和紧集 $K$，在整个 $K$ 上可以用同一常数 $\delta>0$。当 $|\lambda|\le\delta$ 时，按
$$
  (a,\beta,a_q)=(\lambda d_1(q),\,\beta(q),\,\lambda d_1'(q))
$$
代入九个输入，得到联合光滑的系数及一阶修正。在转弯处以外的支撑上可取 $\beta=\cos q/\sin q$，只需在支撑外光滑延拓。

## 一个统一估计

[`Run.mixed_height` 和 `Run.mixed_density`](../../Migration/Carrier/WaveFlow/PatchBounds.lean) 分别对应归一化高度修正 $U=Y_1/\sin q$ 和密度修正 $W=V_1$。任取非负整数 $j$，都有一个 $C_j>0$，使 $F=U,W$ 分别满足
$$
 |\partial_q^j\partial_\theta^k F(r,q,\theta)|
 \le C_j|\lambda|\, k!\, e^{r/2}
$$
对所有 $q\in K$、$k\ge0$、$r\le0$ 和 $\theta\in\mathbb R$ 成立。`Run.off` 还证明了当 $d_1(q)=d_1'(q)=0$ 时输入和修正都为零。

## 证明要点

[`Pattern.realize`](../../Migration/Carrier/WaveFlow/AnalyticFields.lean) 从已选定的相位解构造比例系数 $D-1$ 的解析表示。`strain_value` 和 `transport_value` 确认重构的应变与通量就是原方程中的 $B,J$。

`input_diff` 对任意有限的 $\beta$ 都成立。紧性给出共同的振幅区间。因为 $\lambda=0$ 时每个修正都恒为零，对慢变量求导后仍在零振幅处消失。沿振幅方向应用中值估计得到 $|\lambda|$ 因子，快变量估计来自带权傅里叶级数。

这里的混合估计针对两个空间变量。将其用于原方程残差还要验证时间微分和一阶抵消。

## 接续证明

[高度和密度通量的一致二阶余项](../SignedRemainder/README.zh.md)证明带时间衰减的统一二阶余项估计。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.WaveFlow.PatchBoundsAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 41 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/WaveFlow/PatchBoundsAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.WaveFlow` 中 887 个声明，其中 682 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
