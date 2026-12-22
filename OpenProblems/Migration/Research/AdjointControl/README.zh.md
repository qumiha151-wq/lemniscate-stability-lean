# 核对具体二阶系统的伴随方程

[`Law.erase`](../../Migration/Carrier/Macro/AdjointControl.lean) 处理第 9 节旋转到主方向后的方程

$$
y_t-\operatorname{diag}(c,-c)y_{xx}-By_x-Cy=f.
$$

$c$ 为光滑正速率，$B,C$ 的每个元素都是光滑周期函数，允许复值。[`Law.matrix`](../../Migration/Carrier/Macro/DiffusionSystem.lean) 是空间部分的实际傅里叶矩阵。Lean 已证明该矩阵满足[二阶增长界](../../Migration/Carrier/Macro/SystemOrder.lean)。

## 转置后的符号

采用复双线性配对。记 $F=\operatorname{diag}(c,-c)$。若泛函在自由端点测试的像上为零且在空间频率上快速衰减，则重建出的 $u$ 满足

$$
u_t=-\partial_x^2(F^\mathsf T u)+\partial_x(B^\mathsf T u)-C^\mathsf T u.
$$

[每个傅里叶块的符号](../../Migration/Carrier/Macro/AdjointSymbol.lean)和[两个分量相加的公式](../../Migration/Carrier/Macro/TransposedColumns.lean)都已验证。展开乘积后，除了主部，转置空间算子的每个块只余下

$$
(F_{ij,xx}-B_{ij,x}+C_{ij})u_i+
(2F_{ij,x}-B_{ij})\partial_xu_i.
$$

[低阶估计](../../Migration/Carrier/Macro/LowerBlock.lean)只用这些固定系数在紧时间区间和一个周期上的上界。[`Law.controlled`](../../Migration/Carrier/Macro/AdjointControl.lean) 因此给出带权能量估计所需的不等式，两个主部的符号都与原方程相反。由[伴随唯一性](../AdjointUniqueness/README.zh.md)可知泛函为零。

这里仍要求泛函具有快速衰减。要将这个结论用于任意有界的湮灭泛函，需要验证近似逆的误差确实具有一阶增益。

## 接续证明

[统一零频率的近似逆和一阶误差增益](../TrialEquation/README.zh.md)构造使伴随关系反复提高频率衰减的近似逆。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Macro.AdjointControlAudit`。本组 11 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 332 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Macro/AdjointControlAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Macro` 中 450 个声明，其中 304 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
