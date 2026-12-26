# 回到物理时间与能量损失测度

[原稿第 5 节](../LongChords/PhaseCoordinates.md) · [每个时刻的能量](../PhaseContinuity/README.zh.md) · [Lean 主定理](../../LengthGrowth/LongChords/PhaseLoss.lean)

## 从正速度时刻确定逆变换

设 $t:[0,1]\to[0,T]$ 非降、满射且绝对连续，$m$ 是新时间上的绝对连续能量，满足 $m'=t'-\Delta$，$\Delta>0$。设 $M$ 在物理时间内部连续，并在几乎所有 $t'>0$ 的内部时刻满足 $M(t(\tau))=m(\tau)$。

[`Transport.Link.left`、`Link.all`](../../LengthGrowth/LongChords/InteriorInverse.lean) 先由微积分基本定理得到 $m(\tau)=m(0)+t(\tau)-\Delta\tau$。对任一 $0<t(\tau)<T$，在其前后都能找到满足匹配关系、物理时间任意接近 $t(\tau)$ 的点。连续性给出
$$
 H(t(\tau))=\tau,\qquad H(s)=\frac{m(0)+s-M(s)}{\Delta}.
$$
因此内部没有停时区间，匹配关系处处成立。`Scale.pin` 还表明，在正速度时刻几乎处处等于常数的非增相位代表在内部恒等于该常数。

## 零速度集合与损失测度

设 $[a,b]\subset(0,T)$ 且 $M$ 在该段绝对连续。[`Change.push` 和 `Change.product`](../../LengthGrowth/LongChords/PhaseSubstitution.lean) 用半直线上的取值确定测度，证明
$$
 t_\#(d\tau|_{(H(a),H(b)]})=H'(s)\,ds|_{(a,b]},\qquad
 H'(t(\tau))t'(\tau)=1\quad\text{几乎处处}.
$$
特别地，$t'=0$ 的内部集合为零测集。

`Link.physical_convergence` 假定预极限时间映射和新时间能量分别一致收敛，原能量非增且绝对连续，$M$ 满足有效能量恒等式。结论是逆时间映射和物理时间能量在内部紧区间上一致收敛，且对该区间上的任意连续函数 $\psi$，
$$
 \int_a^b \psi(-E_j')\longrightarrow \int_a^b \psi(-M').
$$
证明先作分部积分，再用多项式一致逼近。误差只依赖能量的端点降幅。这里不对两个外端点处的能量损失作结论。建立新时间下的预极限收敛和正速度时刻的匹配是该定理之前的步骤。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.PhaseLossAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 178 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/PhaseLossAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords` 中 350 个声明，其中 225 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
