# 对低阶扰动一致的精确右逆

[`Assembly.uniform_inverse`](../../Migration/Carrier/Assembly/PerturbedInverse.lean) 适用于长周期主项 $\mathcal H(U)+V_\tau+cJV$ 加上一组低阶项。给定任意固定上界 $D$，先确定带宽和逆的常数。所有充分大的周期数、所有满足下列条件的低阶项都适用。逆对原始右端线性，并同时满足[两种时间范数下的估计](../PhysicalParametrix/README.zh.md)。

## 需要验证的低阶条件

用 $C$ 和 $L$ 分别表示 `Planar` 和 `Vertical` 中水平位移与微观位移的上界。低阶项 $P$ 对位移和速度线性，在连续输入上与时间空间的包含映射可交换，并在两种时间范数下满足

$$
\|P(U,V)\|_{j,p}\le D\left(\eta C+\frac{C+L}{n}\right).
$$

这三个条件由 `Compatible` 给出。取 $P=0$ 就得到主项本身的精确右逆。要覆盖[原始微分](../../Migration/Carrier/PhysicalLinearization.lean)，还需要对具体的变系数余项证明这三个条件。

## 主项如何验证

[`physical_row`](../../Migration/Carrier/Assembly/HorizontalLaw.lean) 把慢时间的矩阵行写为物理导数。二阶项系数为 $\kappa$，一阶项系数为 $\kappa/n$，零阶矩阵为零。因而只需要两个有界的导数输入。`spatial_rows` 逐行验证卷积收敛。

`principal_linear` 和 `principal_common` 验证主项的线性与两种时间空间间的相容。`Lower.near` 再合并上面的余项估计，最后用[右端修正](../SimultaneousRepair/README.zh.md)消去误差。

## 接续证明

[原始近似曲线在加权傅里叶范数中的误差](../DefectSeries/README.zh.md)证明实际右端在加权系数范数中为二阶小量，并给出一般双周期系数引理。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Assembly.PerturbedInverseAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 568 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Assembly/PerturbedInverseAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Assembly` 中 230 个声明，其中 133 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
