# 从谱方程回到傅里叶方程

[`Frozen.restore_equation`](../../Migration/Carrier/Evolution/RestoreEquation.lean) 把[全部谱通道的解](../SpectralSuperposition/README.zh.md)换回原来的两个傅里叶指标。固定慢频率 $n$ 和快频率 $l$。记还原后的输入、解、时间导数、谱乘积依次为 $f,y,z,w$。Lean 同时验证

$$
y_{nl}(t)-y_{nl}(s)=\int_s^t z_{nl}(u)\,du,
\qquad
z_{nl}+\sum_m c_m w_{n-m,l}=f_{nl}.
$$

第二个等式在所选时间空间中成立，且级数收敛。这里 $w$ 是谱系数乘以 $\mu_i$ 后换回的结果。

## 时间乘积的含义

对一般 $L^1$ 输入，[乘法](../../Migration/Carrier/Evolution/TimeProduct.lean)直接构造为几乎处处的逐点乘积。其[线性算子](../../Migration/Carrier/Evolution/TimeMultiplier.lean)的范数至多为连续乘子的最大模，和连续路径上的乘法相容。

求和时有一个容易忽略的区别。时间积分输入仅保证 $y$ 在连续路径范数中保留原有的空间阶数。处理 $\mu_i y_i$ 时必须换到有四阶增益的时间范数，再做[绝对收敛的换序](../../Migration/Carrier/Evolution/AcrossSeries.lean)。[积分恒等式](../../Migration/Carrier/Evolution/RestorePaths.lean)分别在连续路径和积分等价类中求和，所以不需要假设 $w$ 在时间上一致有界。

## 接续证明

[式 (10.8) 的两个右端和四阶算子](../FrozenEquation/README.zh.md)识别四阶算子，并区分周期投影与非周期输入。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Evolution.RestoreEquationAudit`。本组 11 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 180 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Evolution/RestoreEquationAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Evolution` 中 523 个声明，其中 374 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
