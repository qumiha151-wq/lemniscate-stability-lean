# 从原周期方程得到公共空间上的双射

[`Params.invertible`、`Params.right`、`Params.left` 和 `Params.smooth`](../../Migration/Carrier/MovingDensity/DomainEquivalence.lean) 适用于 $0<d\le 1/200000000$、$\Re\omega=1/2$ 的整个范围。

## 每个状态都给出原方程的解

把[三行算子](../ParameterOperator/README.zh.md)的输出记作 $(G,J,P)$。因 $M>0$、$\omega\ne0$，可逐行解出 $z_q,b_q,I_q$。取 $a=b(0)$ 和 $A=2a/(\omega+4)$，定义域中的恒等式给出 $b=a+\sin(q)r$，包括两处转弯点。若两状态输出相等，原方程的唯一性先给出五个函数相等，求导再给出其余三个分量相等。

## 每组数据都能达到

反向取原方程的周期解。对反射恒等式求导，导函数的反射符号翻转。方程给出导函数的连续性，周期性给出有界性。因此八个分量同时属于公共定义域，逐行代回恰好还原输入数据。由有界逆定理得到两侧逆。前一节的逆映射光滑性现已适用于每个允许的参数点。

## 接续证明

[所有阶的对数厚度方程](../LogEquation/README.zh.md)给出任意阶的三角递推，允许数据随厚度变化。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.MovingDensity.DomainEquivalenceAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 29 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/MovingDensity/DomainEquivalenceAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.MovingDensity` 中 276 个声明，其中 165 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
