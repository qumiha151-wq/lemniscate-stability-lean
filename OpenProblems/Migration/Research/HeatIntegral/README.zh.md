# 消去热模态乘积的对数损失

[`intrinsic_mass`、`slope_mass`](../../Migration/Carrier/TimeAlgebra/HeatIntegral.lean) 在式（4.11）需要的频率积分里消去了对数损失。设 $\sigma_j$ 是衰减率 $r\ge1$ 的反射热模态变换。若 $j<J$，在[逐模态估计](../HeatSpectrum/README.zh.md)里临时将频率尺度取为 $2\sqrt r$，便有
$$
 |\sigma_j(\xi)|\le \frac{2C_Jr^j}{r}E_{1,2}(\xi/r),\qquad
 \int_{\mathbb R}|\sigma_j(\xi)|\,d\xi\le16C_Jr^j.
$$
这里 $E_{1,2}$ 是阶数为一、尺度固定为二的包络。积分换元恰好消去 $1/r$。求和后，去掉首谐波的斜率及其第 $j$ 阶时间导数的频谱积分一致地不超过 $16 C_J (4m^2)^j D_*$。

## 乘法的改进

[`multiply`](../../Migration/Carrier/TimeAlgebra/IntegralProduct.lean) 同时利用逐点包络与实际的频谱积分。若两项分别有包络常数 $A,B$，频谱积分分别不超过 $A_1,B_1$，则乘积的包络常数可取
$$
 2^{K+2}(A B_1+B A_1).
$$
对热模态这比单纯使用[一般乘积估计](../FourierProduct/README.zh.md)少了 $\log N$。归一化与反演等式保持不变。

## 接续证明

[式（4.11）的无对数界](../WeightedSlopeSquare/README.zh.md)将乘积估计用于真实的加权平方差及其导数，得到没有对数损失的精确幂次。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.TimeAlgebra.HeatIntegralAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 22 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/TimeAlgebra/HeatIntegralAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.TimeAlgebra` 中 72 个声明，其中 59 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
