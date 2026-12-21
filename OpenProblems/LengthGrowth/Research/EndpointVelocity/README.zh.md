# 式 (7) 中的两端速度

[`Motion.signed_velocities`](../../LengthGrowth/TwoEnds/SignedVelocity.lean) 确定两端速度的线性部分。[`Motion.gamma_pairs`](../../LengthGrowth/TwoEnds/GammaPair.lean) 给出它在时间加权空间中的算子界。

## 中心项与两端符号

对长度 $A$ 的一侧，令 $K_A$ 为正向截断轮廓，定义

$$
\gamma_A v=U'(0)v(0)+2\int_0^A(K_A''+K_A^3)v\,dx.
$$

由于 $K_A(0)=0$、$K_A'(A)=v'(A)=0$，这恰好是[固定中心原函数的一阶变化](../../LengthGrowth/TwoEnds/EndVariation.lean)在正端的相反数。使用向外坐标时，记 $v_+(x)=u(x)$、$v_-(x)=u(-x)$，于是

$$
(\Gamma_+u,\Gamma_-u)=(\gamma_{L_+}v_+,-\gamma_{L_-}v_-).
$$

[`gamma_bound`](../../LengthGrowth/TwoEnds/GammaFamily.lean) 给出 $|\gamma_A v|\le C\sqrt A\,\|v\|_{H^2}$，包括中心处的迹项。

## 时间权重

把曲率的三个低阶分量乘以 $e^{\eta t}$，两端速度乘以 $e^{\eta t/2}$，后者比前者少一个 $e^{-\eta t/2}$ 因子。[长度估计](../../LengthGrowth/TwoEnds/WeightedVelocity.lean) 给出

$$
e^{-\eta t/2}\sqrt{l+\omega t}\le (3+2\omega/\eta)\sqrt l
\qquad(t\ge0,\ l\ge1).
$$

当两侧初始长度都在 $[1,2R]$ 时，[双侧映射](../../LengthGrowth/TwoEnds/PairedRates.lean)从曲率的时空分量到两个速度的 $L^2$ 空间，算子范数至多为 $C\sqrt R$。连续的低阶轨道给出连续的速度代表。[`physical_rates`](../../LengthGrowth/TwoEnds/GammaPair.lean) 验证解除时间权重后得到原速度。

## 接续证明

[积分与极限](../EndDisplacement/README.zh.md)从加权速度恢复两端位移。

## 复核

在 [LengthGrowth](../../) 运行 `lake build LengthGrowth.TwoEnds.EndpointVelocityAudit`。本组 9 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 965 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/TwoEnds/EndpointVelocityAudit.lean)覆盖本次导入的 `LengthGrowth.TwoEnds` 中 2068 个声明，其中 1436 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
