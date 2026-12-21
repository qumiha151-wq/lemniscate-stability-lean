# 式 (6) 的双端受约束右逆

[`Closing.equation_six`](../../LengthGrowth/TwoEnds/EquationSix.lean) 证明[第 3 节](../RotatingFront/AllTurning.md)的线性问题。令 $R=L_0$，两侧初始长度为 $l=R+n\pi/2$ 和 $m=R-n\pi/2$。当 $R$ 足够大时，对所有 $|n\pi|\le R$ 的整数 $n$，可以共用同一个权重指数、长度下限和常数 $C$。

对实受迫项 $g$ 和两项初始读数 $h$，存在关于 $(g,h)$ 的有界实线性解算子，满足

$$
\mathcal L u=g,\qquad D\mathcal C(K_0)u(0)=h,\qquad
\|u\|_X\le C\left(\|g\|_Y+\frac{|h|}{\sqrt R}\right).
$$

[`AtLength` 与 `LinearResult`](../../LengthGrowth/TwoEnds/ConstrainedFlow.lean) 同时给出手稿中的 $C(\sqrt R\|g\|_Y+|h|)$ 界。使用的是实际截断算子，包含中心迹和非局部积分项。解满足空间边界条件、时间弱方程与中心拼接条件，两个低阶连续轨道给出初始值。

## 从参考方程到实际方程

1. [参考方程](../JointReference/README.zh.md)有满足初始约束的右逆 $S$。把换算子的影响写成受迫项的改变量 $-Tu$。
2. [固定读数](../../LengthGrowth/TwoEnds/FixedReadings.lean) $h$，只需求 $f-TS(f,h)=g$。令 $S_0f=S(f,0)$，实际需要反演的算子是 $I-TS_0$。当 $\|T\|C_0\le1/2$ 时这个逆存在，$C_0$ 是参考方程的常数。
3. 由 $f=g+TS(f,h)$ 得 $\|f\|+|h|/\sqrt l\le 2(\|g\|+|h|/\sqrt l)$。[扰动估计](../../LengthGrowth/TwoEnds/FixedBounds.lean)保留了初始读数的长度因子。
4. [截断差的指数衰减](../../LengthGrowth/TwoEnds/ExactConstrained.lean)保证两端足够长时只需一个阈值。由 $R/2\le l,m\le 3R/2$ 将估计[统一换算到 $R$](../../LengthGrowth/TwoEnds/ScaleConstrained.lean)。

[`all_turns_linear`](../../LengthGrowth/TwoEnds/EquationSix.lean) 使用已验证的三零点轮廓和残差指数 $1/512$，并给出 $0<\eta<\min(1/8,\omega/1024)$。结论限于受约束线性演化。任意转数下的全时间非线性演化还涉及式 (7) 及后续光滑化和几何重建。

## 接续证明

[两端速度的线性项](../EndpointVelocity/README.zh.md)把受约束解与两个长度方程联系起来。

## 复核

在 [LengthGrowth](../../) 运行 `lake build LengthGrowth.TwoEnds.EquationSixAudit`。本组 7 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 957 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/TwoEnds/EquationSixAudit.lean)覆盖本次导入的 `LengthGrowth.TwoEnds` 中 1939 个声明，其中 1371 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
