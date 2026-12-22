# 全频率的主项近似右逆

[`parametrix`](../../Migration/Carrier/Assembly/PhysicalParametrix.lean) 对长周期上的任意右端 $f$ 给出水平位移 $U$、标量微观位移 $V$ 和各自的物理时间导数。取任意非负整数 $j$，空间权重是 $(1+|q/n|)^j$。两种时间范数 $p=1,\infty$ 共用同一构造，连续输入在两种空间里得到的位移与速度一致。

## 常数的先后顺序

先确定 $C,K$，再任取 $0<\eta\le1/2$，随后确定 $L_\eta,Q_\eta,J_\eta$。对所有充分大的 $n$，设 $\mathcal H$ 为水平法向主项，$c=|Z|^{-4}$，则

$$
\|\mathcal H(U)+V_\tau+cJV-f\|_{j,p}
\le (\eta K+Q_\eta/n)\,\|f\|_{j,p}.
$$

[`AllFrequencies`](../../Migration/Carrier/Assembly/AllFrequencies.lean) 中的 `Planar`、`Vertical` 和 `Estimate` 同时控制解。用 $\kappa$ 表示固定的时间尺度常数。

| 量 | 上界 |
|---|---|
| $\|\partial_x^r U_\tau\|_{j,p}$，$0\le r\le4$ | $\eta^r C\|f\|_{j,p}$ |
| $\|\partial_x^{r+2}U\|_{j,p}$，$0\le r\le4$ | $\kappa^{-1}\eta^r C\|f\|_{j,p}$ |
| $\|U_x/n\|_{j,p}$ | $\kappa^{-1} C\|f\|_{j,p}$ |
| $\|V_\tau\|_{j,p}+\|V\|_{j+4,p}$ | $L_\eta\|f\|_{j,p}$ |
| $\|\partial_x^r U\|_{j,\infty}$，$0\le r\le4$ | $\eta^r C\|f\|_{j,1}$ |
| $\|V\|_{j,\infty}$ | $J_\eta\|f\|_{j,1}$ |

## 如何相加

[中心频带](../CenterBalance/README.zh.md)先按慢频率乘以平滑权重的倒数。在中心输入的支集上，这至多引入 $2^{j+4}$。`input_identity` 证明平滑还原后，这部分与其余频率相加精确得到 $f$。非中心部分采用每个剩余类自己的相位，只有 $1/n$ 量级的误差。这样选定 $\eta$ 后只需要增大 $n$。

这里的 $U$ 由平滑权重控制，允许有高频尾部。原稿第 10.4 节使用紧支集截断。该定理处理修正位移的主项，还需控制[完整微分](../../Migration/Carrier/PhysicalLinearization.lean)中的其余项并消去误差。

## 接续证明

[两种时间范数下同时消去误差](../SimultaneousRepair/README.zh.md)给出从近似解到精确解的充分条件和常数。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Assembly.PhysicalParametrixAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 564 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Assembly/PhysicalParametrixAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Assembly` 中 99 个声明，其中 49 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
