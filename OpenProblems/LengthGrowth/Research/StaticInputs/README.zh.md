# 式 (7) 的独立误差与精确初始约束

[`Motion.all_leading`](../../LengthGrowth/TwoEnds/LeadingSolution.lean) 把两条臂上与未知量无关的误差代入[带初始约束的线性演化](../LinearSystem/README.zh.md)，同时保留式 (7) 第三行的完整非线性闭合条件。

设 $R$ 足够大，$|n\pi|\le R$。存在与 $n,R$ 无关的 $B,C>0$ 和 $0<\eta<\omega/1024$，使这一系统在指定解族的小球内有唯一输入 $x$，满足

$$
\|x\|\le 2B e^{-R/512}.
$$

这里的 $x$ 包括两侧的曲率受迫项、两个初始读数及两侧的速度输入。完整的式 (7) 还含依赖未知量的演化余项。

## 符号与权重

在各自向外的坐标中用正端剖面作计算。记 $E=\mathcal B(K)-K_\tau$，$b=-G[K](L)-\omega$。换回有向曲率后，[两臂输入](../../LengthGrowth/TwoEnds/PairedInput.lean)为

$$
g=e^{\eta\tau}(E_+,-E_-),\qquad
q=e^{\eta\tau/2}(b_+,b_-).
$$

曲率随反射变号。左端长度方程还要换算向外的方向，所以两个长度输入同号。Lean 同时验证曲率输入在复值函数空间中取实值。

[加权估计](../../LengthGrowth/TwoEnds/ResidualWeight.lean)先在每个时间截面上得到 $C e^{-R/512}e^{-\eta\tau/2}$ 的界。最后一个因子的时间 $L^2$ 范数为 $1/\sqrt{\eta}$。[单臂构造](../../LengthGrowth/TwoEnds/IndependentArm.lean)给出实际空间中的元素，并证明它们逐层几乎处处等于上述公式。

## 初始闭合如何进入估计

[`Base.size`](../../LengthGrowth/TwoEnds/BaseSources.lean) 把两类输入及初始闭合缺陷放在同一个乘积范数里。[`fixed_size`](../../LengthGrowth/TwoEnds/ForcedClosure.lean) 从压缩常数 $1/2$ 得到解的范数不超过映射在原点范数的两倍，因而保留 $e^{-R/512}$ 的衰减率。

## 接续证明

[每一时刻的曲率与斜率](../EveryTime/README.zh.md)给出取向、端点和一致估计。

## 复核

在 [LengthGrowth](../../) 运行 `lake build LengthGrowth.TwoEnds.StaticInputsAudit`。本组 8 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 992 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/TwoEnds/StaticInputsAudit.lean)覆盖本次导入的 `LengthGrowth.TwoEnds` 中 2343 个声明，其中 1622 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
