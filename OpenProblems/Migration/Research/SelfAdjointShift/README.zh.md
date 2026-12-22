# 从傅里叶矩阵构造紧自伴逆算子

[`shifted_inverse`](../../Migration/Carrier/Frequency/SelfAdjointShift.lean) 对每个 $|\xi|\le 1$，在圆周 $L^2$ 上得到一个紧、单射、自伴的算子 $S$。记 $e_n$ 为傅里叶正交基，$r_n=|n+\xi|$，$B$ 为[实际矩阵](../CellMatrix/README.zh.md)的低阶部分。对某个 $L\ge 1$，它满足

$$
S((L+r_n^4)e_n+B e_n)=e_n \qquad(n\in\mathbb Z).
$$

这里只对矩阵列写等式，避免事先假设无界算子的定义域或特征函数的光滑性。所需条件是 $U,V$ 的傅里叶系数有共轭对称性，以及[公共控制序列](../../Migration/Carrier/Frequency/LowerColumn.lean)的多项式加权绝对收敛。实值光滑周期系数满足这些条件。

## 构造

1. 取对角算子 $R e_n=(L+r_n^4)^{-1}e_n$。由[共轭对称性](../../Migration/Carrier/Frequency/HermitianRows.lean)和逐行估计，$\|B e_n\|_2\le C(1+r_n)^2$。
2. [四阶分母的估计](../../Migration/Carrier/Frequency/QuarticShift.lean)给出

$$
\frac{(1+r_n)^2}{L+r_n^4}\le \frac{32}{(1+|n|)^2}.
$$

先控制尾部再控制有限项，可令[左边的总和](../../Migration/Carrier/Frequency/SmallShift.lean)任意小。由[秩一算子的绝对和](../../Migration/Carrier/Frequency/CompactColumns.lean)得到紧算子 $R$ 和有界算子 $BR$，且可取 $\|BR\|<1$。
3. [诺伊曼级数](../../Migration/Carrier/Frequency/ShiftEquiv.lean)给出 $A=I+BR$ 的有界逆。令 [`S`](../../Migration/Carrier/Frequency/Resolvent.lean) $=RA^{-1}$。在向量 $A e_n$ 上验证对称性，再经[连续延拓](../../Migration/Carrier/Frequency/SymmetricFrame.lean)得到整个空间上的自伴性。

这一步给出了构造完备特征基所用的有界算子。从其抽象特征向量恢复原微分方程还需证明。

## 接续证明

[光滑雅可比特征基的存在与一致估计](../CompleteJacobi/README.zh.md)将移位逆算子的特征向量还原为原方程的经典解。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Frequency.SelfAdjointShiftAudit`。本组 12 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 84 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Frequency/SelfAdjointShiftAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Frequency` 中 470 个声明，其中 337 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
