# 从可解右端的稠密性构造有界线性右逆

[`graph_inverse`](../../Migration/Carrier/Macro/GraphInverse.lean) 用线性关系 $R(u,f)$ 表示“$u$ 解右端为 $f$ 的方程”。右端空间 $F$ 是复巴拿赫空间，解空间只需赋范。这个结论允许解不唯一。

假定已有有界线性试解 $P$ 和误差 $K$，使 $R(Px,x-Kx)$ 对每个 $x$ 成立，且 $K$ 能在算子范数下用有限秩映射逼近。若每个在可解右端上恒为零的连续线性泛函都是零，就存在有界线性算子 $Q$ 满足 $R(Qx,x)$。

## 证明

1. 对可解右端的闭包取商。若商非零，分离泛函给出矛盾。因此可解右端稠密。
2. 设 $\mathcal S$ 为所有能线性有界地选取解的右端算子组成的子空间。对每个可解的 $y$ 与连续线性泛函 $\varphi$，秩一映射 $x\mapsto\varphi(x)y$ 属于 $\mathcal S$。由[稠密性](../../Migration/Carrier/Macro/DensePairs.lean)，所有秩一映射都在它的闭包中。因此 $K$ 也在闭包中。
3. 已知 $I-K\in\mathcal S$，所以可取 $Y\in\mathcal S$ 使 $\|I-Y\|<1$。将 $Y$ 对应的解算子与 $Y^{-1}$ 复合即可。

## 本问题的时间近似

[有限覆盖上的连续权重](../../Migration/Carrier/Macro/SamplingWeights.lean)将连续路径的有限次采样变成有限秩算子。对导数有一致界的积分方程，[`time_sampling`](../../Migration/Carrier/Macro/SamplingEvolution.lean) 给出算子范数逼近。[`Law.remainder_approx`](../../Migration/Carrier/Macro/KernelApproximation.lean) 据此验证每个固定输入和输出频率之间的余项算子。

从单个矩阵元到整个绝对可和系数空间，还要使用频率尾部的界。

## 接续证明

[从逐个频率到整个余项算子](../TotalAdjoint/README.zh.md)在系数绝对可和的巴拿赫空间中完成余项逼近。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Macro.KernelApproximationAudit`。本组 11 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 353 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Macro/KernelApproximationAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Macro` 中 598 个声明，其中 429 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
