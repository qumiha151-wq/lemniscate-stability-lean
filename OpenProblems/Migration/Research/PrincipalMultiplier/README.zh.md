# 变系数的统一幂次估计

[`common_coefficients`](../../Migration/Carrier/Damped/PrincipalMultiplier.lean) 适用于任意光滑双周期实系数 $\alpha$，只要求它在所选紧时间段内为正。沿 $(t,x/N,x)$ 读取系数。可一次选定 $d>0$ 与正整数 $k$，使 $\beta=1-\alpha/d$ 满足

$$
0<\beta<1,\qquad \|\beta^k\|_j\le 1/4.
$$

同一个 $d,k$ 对所有长周期和所有时间子区间成立。还同时控制 $\beta$ 的一阶时间导数和前四阶空间导数。

## 为什么能控制整个傅里叶级数

仅有逐点的 $0<\beta<1$，并不能直接用乘法不等式让 $\|\beta\|_j^k$ 变小。[`power_bound`](../../Migration/Carrier/Damped/SmallPowers.lean) 把幂次换成 $z=1/(k+1)$，令 $r=-\log\beta>0$，于是

$$
\beta^k=\exp(r(1-1/z))=z\,Q(z,r).
$$

利用已验证的光滑延拓，$Q$ 在 $z=0$ 处仍然光滑。对这个紧参数族只做一次双周期傅里叶估计，就有 $\|\beta^k\|_j\le C_j/(k+1)$。这提供了与[常系数四阶求解器](../ConstantInverse/README.zh.md)结合所需的统一小量。

## 接续证明

[变系数四阶方程的统一右逆](../VariableInverse/README.zh.md)通过有限次修正与收缩映射求解变系数方程，并给出解的差值界。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Damped.PrincipalMultiplierAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 772 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Damped/PrincipalMultiplierAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Damped` 中 121 个声明，其中 87 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
