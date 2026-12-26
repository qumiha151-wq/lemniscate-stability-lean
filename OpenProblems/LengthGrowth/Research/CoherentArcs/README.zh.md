# 大尺度弦长的三个结论

[目录](../LongChords/README.zh.md) · [原稿](../LongChords/VariationalChords.md) · [终时变分界](../TerminalCharge/README.zh.md)

设 $X$ 为真实法向自由弹性流。令 $r=T^{1/4}$，$R=\max_{0\le s\le T}s^{1/4}E(s)$，$L_0=L(0)$。下列结果使用全局弧长提升，在一个完整周期上积分。所有常数均为绝对常数。

| 结论 | Lean 定理 | 适用条件 |
| --- | --- | --- |
| 平均弦长 | [`variational_chords`](../../LengthGrowth/LongChords/VariationalChords.lean) | $T>0$，$H\ge1$ |
| 归一化均值趋于零 | [`normalized_limit`](../../LengthGrowth/LongChords/VariationalChords.lean) | $T,H,L(T)$ 都趋于无穷，且最终有 $L(T)\ge cRr$，其中 $c>0$ 固定 |
| 一族子弧的总长 | [`coherent_subarcs`](../../LengthGrowth/LongChords/CoherentArcs.lean) | 子弧内部两两不交，各长至少 $Hr$，各弦长至少为本弧长的 $c$ 倍，$c>0$ 且 $cH\ge4$ |

## 从标量变分到弦长

[`Winner.mean_cost`](../../LengthGrowth/LongChords/LiftedMeans.lean) 分别对两个坐标使用总变差。取 $q=H^{2/3}$，则 $\lambda(Hr)^2=q^3$，两端的偏差可以用二次惩罚项和 $qL(T)$ 控制。相加得到
$$
 \int_0^{L(T)}\frac{|X(s+Hr)-X(s)|}{Hr}\,ds
   \le C\big(L_0+Rr/H^{2/3}\big).
$$
除以 $L(T)$ 即给出相应序列极限。此处没有对 $R$ 的全局有界性作推断。

## 从整周积分到子弧

取 $d=cHr/4$。在子弧 $[a,b]$ 上积分 $X(s+d)-X(s)$，得到两个端点附近长度为 $d$ 的向量积分之差。单位速度使两端的总误差至多为 $2d^2$。于是
$$
 \frac{c}{2}(b-a)\le\int_a^b\frac{|X(s+d)-X(s)|}{d}\,ds .
$$
`Arcs.separate` 要求不同子弧的任意整数周期平移具有不交的内部，允许端点重合。`Arcs.sum` 选取共同的周期起点后求和。对 $cH/4$ 使用整周界，得到子弧总长至多 $8C c^{-1}(L_0+Rr/(cH)^{2/3})$。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.CoherentArcsAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 88 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/CoherentArcsAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords` 中 383 个声明，其中 307 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
