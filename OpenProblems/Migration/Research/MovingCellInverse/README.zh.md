# 移动周期单元的系数方程右逆

[`moving_inverse`](../../Migration/Carrier/CellFourier/MovingCellInverse.lean) 从同一条相位轨迹构造以下对象。

- 近似曲线的归一化法向误差，长周期 $j$ 阶系数范数至多为 $K/n^2$。
- 实际微分的主项和四组余项。`Linearization.differential` 保留对光滑扰动求导的等式。
- 包含四组余项的复系数方程的精确线性右逆。`Answer.proof` 同时给出两种时间范数下的估计、共同解以及由时间积分控制位移上确界的结论。

假定相位轨迹光滑、空间周期，在略大的时间区间上切向量不消失，在目标区间 $[A,B]$ 上满足相位方程，且 $A<B$。对任意固定 $j$，结论适用于所有充分大的周期数 $n$。

## 四组余项为什么足够小

[`JetColumns`](../../Migration/Carrier/CellFourier/JetColumns.lean) 用 24 个实分量记录输入。表中每个水平向量有两个分量，$e=1/n$。

| 对应原微分 | 输入 | 分量数 |
|---|---|---:|
| 斜率 | $e^2 U_x$ | 2 |
| 低阶水平项 | $e U_{xx}, e U_\tau$ | 4 |
| 高阶水平项 | $U_{xxx}$ 至 $U_{xxxxxx}$，$U_{\tau x}, U_{\tau xx}$ | 12 |
| 法向微观项 | $e V$ 至 $e \partial_x^4 V$，$e V_\tau$ | 6 |

每一列的系数由原实线性映射在坐标向量上的值给出。其[双周期展开](../DefectSeries/README.zh.md)有统一上界。用[物理卷积](../../Migration/Carrier/CellFourier/PhysicalProduct.lean)乘以相应的输入，再由 [`compatible`](../../Migration/Carrier/CellFourier/LowerColumnAction.lean) 相加，得到[精确右逆定理](../PerturbedInverse/README.zh.md)所需的全部低阶估计。

这个结果处理系数方程。将解还原到实值曲线、验证逐点微分方程，以及求解非线性问题，仍需单独证明。

## 接续证明

[实值法向方程的逐点还原](../PointwiseInverse/README.zh.md)证明逐点实部公式，包括 Jacobi 散度项和全部余项。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.CellFourier.MovingCellInverseAudit`。本组 5 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 576 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/CellFourier/MovingCellInverseAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.CellFourier` 中 204 个声明，其中 119 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
