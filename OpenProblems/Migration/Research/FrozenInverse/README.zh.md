# 式 (10.8) 的共同线性右逆

[`Frozen.frozen_inverse`](../../Migration/Carrier/Evolution/FrozenInverse.lean) 把式 (10.8) 的方程、投影、端点、线性性和三项估计合成一个定理。核心对象是[`Joint`](../../Migration/Carrier/Evolution/FrozenJoint.lean) 和[`Result`](../../Migration/Carrier/Evolution/FrozenEstimates.lean)。

## 结论

固定一个光滑速率 $c(t,a)$，在慢空间变量 $a$ 上以 $2\pi$ 为周期，在固定慢时间带上有一致正下界。物理时间区间可以改变，只要求慢时间 $t=\sigma\tau$ 留在这条时间带内。

给定 $\rho>0$，考虑 $|\xi|\le1$ 且满足以下条件之一的相位。

| 相位 | 右端 $P_\xi f$ |
| --- | --- |
| $\lvert e^{2\pi i\xi}-1\rvert\ge\rho$ | 全部输入 $f$ |
| $\xi=0$ | 删去两个平移矩后的 $Q_0 f$ |

定义 $\|f\|_{k,j;p}=\sum_{n,l}(1+|n|)^k(1+|l|)^j\|f_{nl}\|_p$。$n$ 是慢频率，$l$ 是快频率，$k,j$ 是任意非负整数。时间空间为 $L^1$ 或带一致范数的连续路径。取 $k=0$ 即得[研究稿](../Simple/Simple.tex)第 10 节的权重。

对两个时间空间有[同一个线性解算子](../../Migration/Carrier/Evolution/FrozenAgreement.lean)，满足

$$
y_\tau+c(\sigma\tau,a)\mathcal J_\xi y=P_\xi f,
\qquad
\|y_\tau\|_{k,j;p}+\|y\|_{k,j+4;p}\le C\|f\|_{k,j;p},
\qquad
\|y\|_{k,j;\infty}\le H\|f\|_{k,j;1}.
$$

给定速率、慢时间带、$\rho,k,j$ 后，$C,H$ 可在选择物理时间区间、时钟速度、允许的相位及特征基之前固定。[`inverse_for_basis`](../../Migration/Carrier/Evolution/FrozenInverse.lean) 允许任取对应的雅可比特征基。

## 怎样读 Lean 证明

1. [输入投影与四阶算子](../FrozenEquation/README.zh.md)给出原傅里叶坐标中的方程。时间导数由积分恒等式刻画。
2. [端点条件](../../Migration/Carrier/Evolution/FrozenBoundary.lean)在原坐标的解上重新取谱系数。正谱值的分量在左端为零，负谱值的分量在右端为零，零谱值的分量恒为零。因此输出仍在投影空间内。
3. [三项估计](../../Migration/Carrier/Evolution/FrozenNorms.lean)将输入换基、按谱值演化和输出换基的常数相乘。[线性性](../../Migration/Carrier/Evolution/FrozenLinear.lean)直接在绝对收敛级数上证明。

这里固定快变量的相位，允许慢变量和时间同时变化。完整曲线的右逆还需要宏观方程以及把两个空间变量限制到同一条长周期曲线上的估计。

## 接续证明

[从两个空间变量回到长周期曲线](../LineMultiplier/README.zh.md)保留所有重合频率，并证明慢变量卷积的交换公式。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Evolution.FrozenInverseAudit`。本组 11 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 200 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Evolution/FrozenInverseAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Evolution` 中 640 个声明，其中 448 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
