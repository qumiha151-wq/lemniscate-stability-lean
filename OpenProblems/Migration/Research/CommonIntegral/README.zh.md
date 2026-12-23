# 让空间导数和端点条件一起通过积分

[`state_bound`、`Lines.integrals`、`sum_read` 与 `Lines.full_bundle`](../../Migration/Carrier/TimeSynthesis/CommonIntegral.lean) 在[共同的空间定义域](../FixedDomain/README.zh.md)中做一次 Bochner 积分。这同时适用于完整解和约化解。

## 整组解的粗界

固定正厚度 $\delta$。状态含有八个连续函数 $y,z,z',b,b',r,I,I'$。在输入频率 $\eta$ 上，若数据满足振幅 $A$ 的空间估计，则

$$
 \|s\|\le 12\,\delta^{-2}\operatorname{loss}(\delta)\,A(1+|\eta|).
$$

已有空间估计直接控制其中六项。对剩下的 $b'$ 和 $I'$ 使用方程，并利用 $\delta^2\le M\le1$。取 $A=K E_k(\eta)$ 后，右侧对频率可积，$k\ge2$ 即可。这里允许常数依赖固定厚度，只用它来证明积分存在。[精细频谱界](../FieldSynthesis/README.zh.md)和[高频误差幂次](../HighFrequencyGain/README.zh.md)仍单独使用。

## 一次积分保留全部空间关系

在每个时刻将实际厚度代入，做带相位的向量积分。结果属于同一个完备空间，保留周期性、各分量的反射对称性、四组空间导数关系以及

$$
 b(q)=b(0)+\sin(q)\,r(q).
$$

在零点和端点都无需另取极限。每个连续线性观测都与这次积分交换。因此可以逐点使用标量频谱估计，又能保留整组解的空间结构。

## 接续证明

[高频近似右逆的三行方程](../HighSystem/README.zh.md)证明两项误差的符号、通量方程的精确性与两端的零值。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.TimeSynthesis.CommonIntegralAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 167 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/TimeSynthesis/CommonIntegralAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.TimeSynthesis` 中 603 个声明，其中 430 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
