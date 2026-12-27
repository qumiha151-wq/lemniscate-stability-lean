# 耗散有界时的端点相位公式

[原稿第 1、3 节](../LongChords/MacroscopicPhase.md) · [绕数与周期](../WindingPeriod/README.zh.md) · [移动时刻的应力](../MovingStress/README.zh.md) · [Lean 证明](../../LengthGrowth/LongChords/EndpointPhase.lean)

`Material.endpoint_phase` 处理公共时钟上任意收敛的时刻序列 $s_j\to s$。在已取得时钟和位置的一致极限、选定时刻的 Frenet 分量配对并与物理耗散和弯曲质量相符的条件下，若该序列的耗散一致有界，则
$$
 b\int \sqrt{S_j}\,d\sigma \longrightarrow
 \int_0^1\sqrt{m(s)|X_y(s,y)|}\,dy.
$$
$S_j$ 是归一化应力的模，$b$ 为标准振荡器的 $U^2/2$ 在整圈上的平均值。该命题也适用于时钟区间的两个端点。

## 有限频率的恒等式

[`Axis.arclengthState`](../../LengthGrowth/LongChords/FrenetArclength.lean) 从 $g>0$ 的周期原函数构造全局弧长换元和逆变换，给出振荡器的微分方程、周期端值及耗散积分。将 $r=\sqrt S$ 和 $V=m W/S^2$ 代入，弯曲坐标上的相位泛函化为
$$
 \int_0^1\sqrt{m|V|}\,dy=\int\frac{u^2/2+\epsilon^2}{r}\,d\sigma.
$$

[`State.vanish`](../../LengthGrowth/LongChords/PhaseCorrector.lean) 利用 $\phi$ 的整圈增量消去
$\epsilon\phi'(U(\phi)^2/2-b)$ 的积分。剩余的两项是
$$
 (r-\epsilon\phi')(U(\phi)^2/2-b)+\epsilon^2/r.
$$
用已知的频率误差和 Cauchy–Schwarz 不等式，得到
$$
 \left|b\int r\,d\sigma-\int_0^1\sqrt{m|V|}\,dy\right|
 \le \epsilon C^4\sqrt{C d}+\epsilon^2 C^2.
$$
这里 $C$ 同时控制归一化长度、$1/r$ 及标准振荡器的相关函数，$d$ 是该时刻的耗散。最后由 `phase_continuity` 将两个归一化应力分量的一致收敛代入积分。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.EndpointPhaseAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 229 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/EndpointPhaseAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords` 中 1871 个声明，其中 1337 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
