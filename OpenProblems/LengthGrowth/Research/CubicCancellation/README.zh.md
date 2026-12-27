# 实际流上的三次测试相消

[原稿第 4 节](../LongChords/MacroscopicPhase.md) · [空间恒等式](../CubicBudget/README.zh.md) · [角度投影](../TranslationProjection/README.zh.md) · [时间估计](../../LengthGrowth/LongChords/CubicCancellation.lean)

取固定平面投影 $l$，在转动的标架上考察角度测试 $h(l(T),l(N))$。记 $r=\varepsilon f_\sigma$，$r'=\varepsilon r_\sigma$，$q$ 是零均值的输运系数。[`Cubic.density_rate`](../../LengthGrowth/LongChords/CubicMotion.lean) 从实际法向自由弹性流推出材料坐标下的关系
$$
 \rho_t=\rho uf/\varepsilon,\quad
 u_t=-(r'+u^2 f)/\varepsilon,\quad
 h_t=-rh'/\varepsilon,\quad
 y_t=(pf-ur)/m-q.
$$

[`Cubic.rectangle`](../../LengthGrowth/LongChords/CubicRectangle.lean) 先在每个材料标签上作时间积分，再交换积分次序。初始端点只用连续性。由此 `Cubic.primitive` 直接接上整圈的空间恒等式。

记 $A=(u^4-6p^2)h-12u^2p h'-2u^4h''$。对任一固定空间测试 $\phi$，`Cubic.cost_bound` 给出
$$
 \sup_{0\le t\le T}
 \left|\int_0^t\!\int A f\phi(y)\,d\sigma\,ds\right|\le C_0\varepsilon.
$$
常数取决于测试和统一界。时间积分的控制来自总能量损失。`Cubic.clock_primitive` 证明变时钟后原函数的等式，`Cubic.cancel` 在[共同子列](../ActivePhase/README.zh.md)上得到
$$
 \sup_{0\le r\le1}\left|\int_0^r
 \alpha_j(\tau)\int A_j f_j\phi(y)\,d\sigma\,d\tau\right|\longrightarrow0.
$$
这里的 $l,h,\phi$ 均固定。将固定方向换成极限应力方向还需要使用强应力恢复。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.CubicCancellationAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 253 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/CubicCancellationAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords` 中 2773 个声明，其中 1934 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
