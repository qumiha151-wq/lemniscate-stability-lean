# 式 (13) 中的局部耗散差额

[验收项 L1 与 L2](../../../Completion.zh.md) · [相位极限式 (13)](../LongChords/MacroscopicPhase.md) · [相位坐标式 (8)](../LongChords/PhaseCoordinates.md) · [两次极限](../ActiveRate/README.zh.md)

记 $S=|W|$，$r=\sqrt S$，$g_*=m/(bS)$，$R=-3\alpha W_y/g_*$，$J=W\cdot R/(2r)$。在正速度切片上，令

$$
 D(q)=\nu(q)-\alpha\int q\,\frac{3|S_y|^2/2+3S^2|\xi_y|^2}{g_*}\,dy .
$$

[局部耗散不等式](../SharpDissipation/README.zh.md)给出 $q\ge0$ 时 $D(q)\ge0$。本步把极限导数写成输运、空间通量和 $D$ 三项。

| Lean 入口 | 核验内容 |
| --- | --- |
| [`Moving.sens`、`Moving.excess`](../../LengthGrowth/LongChords/StressVariation.lean) | 在 $Z=X_y$ 上，$D\phi_0(Z)=W/(2r\sqrt m)$，$\chi(D\phi_0(Z)\cdot Z-\phi_0(Z))=-\sqrt m\,\chi/(2r)$。 |
| [`Moving.factors`、`Moving.cost_eq`](../../LengthGrowth/LongChords/RadialWork.lean) | 对应力表达式求导，按径向与横向分量核对两个系数。 |
| [`Moving.rate`、`Moving.unweighted`](../../LengthGrowth/LongChords/PhaseDeficit.lean) | 极限导数为 $-\int\chi' q_{\rm tr}n-\int\chi'J-D(\chi/r)/2$，其中 $q_{\rm tr}=H/m$。取 $\chi=1$ 得式 (13)。 |
| [`Moving.rigidity`](../../LengthGrowth/LongChords/PhaseDeficit.lean) | 若 $D(1/r)=0$，则对所有连续空间测试函数 $f$ 有 $D(f)=0$。用 $\sup|fr|/r$ 同时控制 $f$ 与 $-f$ 即可。 |

这里的等式描述正速度切片的极限项。还需在时间上与停钟估计合并，才能得到相位不等式。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.PhaseDeficitAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 322 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/PhaseDeficitAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords` 中 4423 个声明，其中 3195 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
