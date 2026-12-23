# 高度和密度通量的一致二阶余项

[`Small.taylor`](../../Migration/Carrier/WaveFlow/SignedRemainder.lean) 处理随振幅 $\lambda$、波数倒数 $h$ 和慢变量 $q$ 联合光滑的波形 $F$。假定 $q$ 在紧集 $K$ 上，$|\lambda|\le\delta$ 且 $|h|\le1$，并且 $F(0,h,q)=0$。定义
$$
 R_F(h)=F(\lambda,h,q)-F(\lambda,0,q)-h\,\partial_h F(\lambda,0,q).
$$
那么在带权波形空间中 $\|R_F(h)\|\le C|\lambda|h^2$。先沿振幅方向对 $\partial_h^2 F$ 用中值估计，再沿 $h$ 方向两次使用中值估计。这样当振幅趋于零时，余项也同步趋于零。

## 通量的散度

记 $L_\beta=\partial_q+2\beta$，其中 $\beta$ 光滑。`Small.remainder` 控制高度余项及其快变量导数。`Small.mass_remainder` 证明
$$
 \left|-\partial_\theta R_F(h)-h\big(L_\beta F(h)-L_\beta F(0)\big)\right|
 \le C|\lambda|h^2 e^{r/2}.
$$
常数对全部 $r\le0$ 和 $\theta\in\mathbb R$ 一致。这里慢变量项前已经有一个 $h$，所以只需估计 $L_\beta F$ 的一次差分。

要把这一结论用于密度方程，仍需识别实际通量在 $h=0$ 的值与一阶导数。

## 接续证明

[修正后的非线性高度和密度通量](../CorrectedFields/README.zh.md)构造修正后的高度残差和密度通量，证明联合光滑性。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.WaveFlow.SignedRemainderAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 42 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/WaveFlow/SignedRemainderAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.WaveFlow` 中 934 个声明，其中 715 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
