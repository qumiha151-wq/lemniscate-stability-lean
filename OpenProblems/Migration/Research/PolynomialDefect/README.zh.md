# 与原误差同一阶的多项式方程

[`Polynomial.clear_eq`](../../Migration/Carrier/Wiener/PolynomialDefect.lean) 证明可以消去未知速度的全部分母。用 $z=X_x\overline T$ 表示曲线导数在载波标架下的复坐标，用 $a,b,c$ 表示 $z$ 的前三个空间导数。令 $h=|z|^2$，$q=\overline z\,a$。对数导数及其前两阶导数乘上相应的 $h,h^2,h^3$，依次变为

$$
q,\qquad h\overline z\,b-q^2,\qquad
h^2\overline z\,c-3h q\overline z\,b+2q^3.
$$

因此五变量方程乘上 $h^3$ 就是多项式。原五变量方程已含三次速度因子，所以这个多项式等于法向误差乘上 $|z|^9$。

## 保留原始方向导数

记基准值为 $z_0\ne0$，慢变量速度为 $r>0$。再乘固定分母的校正因子

$$
\frac{1-9\operatorname{Re}((z-z_0)/z_0)}{|z_0|^9r}.
$$

- `Polynomial.geometric` 证明当相对变化不超过 $1/18$ 时速度仍非零，分子至少为 $1/2$，多项式为零等价于实际法向方程成立。
- `Polynomial.base` 证明在移动近似解处取值正好是原归一化误差。
- `Polynomial.match_derivative` 证明一阶导数仍是[已经求逆的算子](../GeometricInverse/README.zh.md)，包括基准误差非零时的修正项。

这样可以用有限次加法、乘法、共轭和实虚部投影核实[联合不动点](../CoupledSolve/README.zh.md)中的非线性界。

## 接续证明

[多项式非线性余项的统一界](../PolynomialEstimate/README.zh.md)用有限条乘法和共轭规则证明强估计对整个多项式成立。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Wiener.PolynomialDefectAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 594 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Wiener/PolynomialDefectAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Wiener` 中 174 个声明，其中 137 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
