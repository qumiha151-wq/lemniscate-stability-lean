# 相位切片的耗散与时间链式法则

[目录](../LongChords/README.zh.md) · [原稿](../LongChords/PhaseCoordinates.md) · [长度恢复](../LongChords/LengthRecovery.md)

## 闭合条件给出的估计

在周期 $P>0$ 上写 $X_a=\xi/u^2$，其中 $u=r^{-1/2}>0$。$u$ 与单位向量 $\xi$ 的两个分量都绝对连续，弱导数平方可积。记
$$
 M=\int u^2,\qquad
 D=\int(8u^8 u_a^2+u^{10}|\xi_a|^2),\qquad
 A=\int u^6|\xi_a|^2.
$$
[`Slice.coercive` 和 `Slice.expansion_pos`](../../LengthGrowth/LongChords/PhaseCoercivity.lean) 证明
$$
 8M^5\le 25P^6D,\qquad A>0.
$$
固定 $s$，闭合条件给出某个 $t$ 使 $\xi(s)\cdot\xi(t)\le0$。对标量函数 $u^5\xi(s)\cdot\xi$ 应用一维振幅估计，可得 $u(s)^{10}\le25PD/8$。同一对点保证方向导数的平方积分严格为正。`mass_power` 和 `size_power` 给出与方程速度相乘时的逐点恒等式。

## 从几乎处处的切片到整个时间区间

[`Time.Clock.chain`](../../LengthGrowth/LongChords/PhaseTimeTrace.lean) 设 $G$ 是开区间内的满测集，$N$ 是可积函数 $d\ge1$ 的原函数。若每个 $s\in G$ 对应连续函数 $v_s$，且 $v_s(s)=0$，$v_s'(s)=g(s)$，在 $t\in G$ 上有
$$
 v_s(t)\le f(t)-f(s),\qquad |v_s(t)|\le |t-s|d(s)+|N(t)-N(s)|,
$$
则 $f$ 在 $G$ 上有绝对连续延拓，其导数几乎处处为 $g$。

关键在于分割 $[s,t]$，在每一小段中选取 $d$ 受本段平均值控制的正则点。求和并让网格宽度趋于零，得到 $|f(t)-f(s)|\le9|N(t)-N(s)|$。延拓之后，利用支撑函数在接触点求导即可。这个引理本身不预设 $f$ 在例外时刻连续。

上述证明处理有效方程中的空间估计和时间链式法则。原曲线序列向有效方程的极限过程需要单独证明。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.PhaseTimeTraceAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 171 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/PhaseTimeTraceAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords` 中 104 个声明，其中 65 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
