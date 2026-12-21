# 同时满足双端参考方程和两项初始约束

[`Closing.constrained_reference`](../../LengthGrowth/TwoEnds/UniformReference.lean) 给出参考方程的受约束右逆。给定任意小的权重上限，可选 $0<\eta<1/8$ 低于该上限。只要右长 $l$ 和左长 $m$ 足够大且 $m\le4l$，对每个整数 $n$ 都有有界线性解算子，满足

$$
\mathcal L_{\rm ref}u=g,\qquad
D\mathcal C(K_0)u(0)=h,\qquad
\|u\|_X\le C\left(\|g\|_Y+\frac{|h|}{\sqrt l}\right).
$$

$C$ 与 $l,m,n$ 无关。实际截断算子与这里的参考算子相差一个小的线性项。

## 组合方法

由[联合系统](../ClosureSystem/README.zh.md)确定 $f,z$。将参考方程的双侧解 $Sf$ 与[右端校正](../ControlLaw/README.zh.md)相加，得到 $u=((Sf)_++v_z,(Sf)_-)$。

- [相加后的方程](../../LengthGrowth/TwoEnds/ReferenceAddition.lean)保留中心值和二阶导数相等、一阶和三阶导数互为相反数的条件。右侧多出的残差正好补足 $g_+-f_+$。
- [初始条件](../../LengthGrowth/TwoEnds/AssembledLaw.lean)直接使用原闭合函数的 Fréchet 导数。[连续轨道的唯一性](../../LengthGrowth/TwoEnds/ConstrainedInverse.lean)保证零时刻的取值与所选代表无关。
- [范数估计](../../LengthGrowth/TwoEnds/AssembledBound.lean)将两侧解的界 $C_0\|f\|$ 和右端校正的界 $B|z|/\sqrt l$ 相加，再代入联合系统的系数界。

## 接续证明

[实际截断算子的受约束右逆](../EquationSix/README.zh.md)验证式 (6) 和更强的长度估计。

## 复核

在 [LengthGrowth](../../) 运行 `lake build LengthGrowth.TwoEnds.JointReferenceAudit`。本组 9 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 951 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/TwoEnds/JointReferenceAudit.lean)覆盖本次导入的 `LengthGrowth.TwoEnds` 中 1910 个声明，其中 1345 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
