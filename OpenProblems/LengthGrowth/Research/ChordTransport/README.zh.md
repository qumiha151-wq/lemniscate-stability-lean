# 有限弦长的局部相位公式

[验收项 L1](../../../Completion.zh.md) · [原稿式 (12)](../LongChords/MacroscopicPhase.md) · [共同求导时刻](../SimultaneousMotion/README.zh.md) · [Lean 公式](../../LengthGrowth/LongChords/ChordTransport.lean)

令 $X$ 为周期位置，$Z=X_y$，$m$ 为质量，$\nu$ 为时间切片上的损失，$d=\nu(1)=-m'$。把弦的左端点作为积分变量，记

$$
Y_h(y)=\frac{X(y+h)-X(y)}h,\qquad
\phi(z)=(|z|^2+\kappa^2)^{1/4},\qquad
F=\chi\phi(Y_h),\quad P=\chi D\phi(Y_h).
$$

这里 $\kappa>0$，$\chi$ 为任意周期 $C^1$ 测试函数。取 $\chi=1$ 就是原文居中弦的总相位。局部公式中的权重取在左端点。

[`chord_ac` 和 `chord_deriv`](../../LengthGrowth/LongChords/ChordChainRule.lean) 给出 $\sqrt m\int F$ 对公共时钟的绝对连续性和导数。式中使用的二时刻权重来自[精确差分恒等式](../../LengthGrowth/LongChords/ChordVariation.lean)，因此可以直接应用 `Trace.vary`。

## 集中损失怎样进入公式

写 $A(w)=h^{-1}\int_{w-h}^w P(y)\cdot Z(y+h)\,dy$，$P^*(y)=(P(y-h)-P(y))/h$。`split_rate` 对 $h>0$ 给出

$$
\sqrt m\left(\sqrt m\int F\right)' =
\nu(A-F)+d\left(\tfrac12\int F-\int A\right)
-\operatorname{flux}_\nu(\chi'\phi(Y_h))
+m\int P^*\cdot R .
$$

所有空间积分均取一个周期。对可积函数 $G$，$\operatorname{flux}_\nu(G)$ 是以 $\nu-d\,dy$ 作用在 $y\int G-\int_0^yG$ 上。$A$ 连续，故 $\nu(A-F)$ 对含原子的正损失同样有意义。

[`work_split`](../../LengthGrowth/LongChords/SpatialChordRule.lean) 将 $P^*\cdot Z$ 拆成两次平移的差、$F'$ 和测试函数导数项。`primitive_balance` 先积分，再与损失配对，全程只要求位置在空间上 Lipschitz 连续。此处结论限于固定弦长，尚需核验缩短弦长和移除正则化的极限。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.ChordTransportAudit`。本组 5 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 302 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/ChordTransportAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords` 中 3911 个声明，其中 2770 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
