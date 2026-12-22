# 中心频带的标量误差

[`central_inverse`](../../Migration/Carrier/TwoModes/CenterBalance.lean) 把[水平位移](../HorizontalCandidate/README.zh.md)和垂直于平移核的微观解放进同一个标量方程。给定 $j$ 与 $k\ge j+4$，两种时间范数共用一组常数。在选取带宽 $\eta$ 和周期数 $n$ 之前就能确定这些常数。

记 $F$ 为平滑前的双频率输入，$D_{n,R,k}$ 表示先按慢频率乘以 $(1+|m|/R)^{-k}$，再沿 $q=m+n\ell$ 求和。对连续时间的一致范数和时间积分范数，均有

$$
\left\|\mathcal H(U)+V_\tau+cJV-D_{n,R,k}F\right\|_{j,s}
\le \eta C \|F\|_{0,j,s}.
$$

这里 $\mathcal H$ 是水平主项的法向分量，$c=|Z|^{-4}$。$V$ 来自微观补空间。这个估计控制中心频带的主项，尚未计入其他频带或低阶系数。

## 为什么能恢复完整的右端

1. [`path_cancel` 与 `mass_cancel`](../../Migration/Carrier/TwoModes/ClockMultiplication.lean) 证明换时间尺度后，乘以切向量 $Z$ 再除以 $Z$ 仍然互逆。积分范数下的证明利用连续函数的稠密性。
2. [`plane_error` 与 `normal_out`](../../Migration/Carrier/TwoModes/ScalarReadout.lean) 把两分量误差还原成标量。两个法向轮廓的傅里叶系数有任意阶矩，因而限制到长周期时有统一上界。
3. [`split_output` 与 `central_error`](../../Migration/Carrier/TwoModes/CenterBalance.lean) 证明平移核与补空间接受同一平滑权重，重组后右端精确相等。余下的两个误差可直接用三角不等式合并。

## 接续证明

[全频率的主项近似右逆](../PhysicalParametrix/README.zh.md)恢复全部输入，给出两种时间范数下的总误差。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.TwoModes.CenterBalanceAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 562 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/TwoModes/CenterBalanceAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.TwoModes` 中 392 个声明，其中 258 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
