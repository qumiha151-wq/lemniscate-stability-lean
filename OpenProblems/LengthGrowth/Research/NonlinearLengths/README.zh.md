# 完整的两端长度方程与非线性初始闭合

[`Motion.nonlinear_lengths`](../../LengthGrowth/TwoEnds/LengthSystem.lean) 同时解出式 (7) 的第二、第三行。在指定的线性解族内，取 $R$ 充分大，$|n\pi|\le R$，$r=e^{-R/1024}$。对任意给定的曲率受迫项 $g$，只要 $\|g\|\le r/2$，就有唯一一组范数不超过 $r$ 的输入满足这两行及曲率的线性方程。

同一定理允许 $g=F(x)$ 依赖未知输入，条件是 $\|F(0)\|\le r/2$，且在球上 Lipschitz 常数至多 $1/2$。应用于式 (7) 第一行的具体非线性受迫项还需验证这两个条件。

## 速度输入

[`speed_lipschitz`](../../LengthGrowth/TwoEnds/RateLipschitz.lean) 将[逐时差值界](../PrimitiveBoundsTime/README.zh.md)转成整个正半轴上的 $L^2$ 估计

$$
 \|q_x-q_y\|_2\le B R^2 e^{-R/1024}\|x-y\|.
$$

这里 $q$ 已含速度权重 $e^{\eta t/2}$。两端使用乘积的最大范数，因此[合并后](../../LengthGrowth/TwoEnds/PairedCorrections.lean)仍可用同一常数。加回与未知量无关的速度输入不改变这个差值界。

## 实际长度

在各自向外的坐标中，设 $\ell_\pm=L_\pm+b_\pm$。[`span_law`](../../LengthGrowth/TwoEnds/PhysicalLengths.lean) 验证

$$
 \ell_\pm'(t)=-G_{b_\pm}(K_\pm+v_\pm)(L_\pm(t)).
$$

左臂同时反向取坐标和曲率，故上式的两个负号对应有向区间里的相反符号。等式在 $t=0$ 按右导数理解。两臂均保持正长度。

[`span_c1`、`span_limit` 与 `span_bound`](../../LengthGrowth/TwoEnds/LengthContinuity.lean) 给出 $[0,\infty)$ 上的连续可微性、每一侧位移的有限极限以及

$$
\max_\pm |b_\pm(t)|\le C\sqrt{R/\eta}\,e^{-R/1024}.
$$

这一结论对满足速度方程的整个输入球成立。

## 接续证明

[曲率方程的五个系数](../FiveCoefficients/README.zh.md)推导第一行的非线性受迫项并分别估计。

## 复核

在 [LengthGrowth](../../) 运行 `lake build LengthGrowth.TwoEnds.NonlinearLengthsAudit`。本组 10 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1036 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/TwoEnds/NonlinearLengthsAudit.lean)覆盖本次导入的 `LengthGrowth.TwoEnds` 中 2783 个声明，其中 1946 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
