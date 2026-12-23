# 偶热解、时空导数与两端的商

[`Regular.joint`、`Regular.terminal`、`Regular.equation`](../../Migration/Carrier/EvenHeat/EvenEvolution.lean) 将[余弦初值](../EvenReconstruction/README.zh.md)延拓为实际解。对 $t\le0$，
$$
 U(t,q)=\sum_{i\ge0} a_i\,e^{(\omega_i^2-1)t}\cos(\omega_iq),
 \qquad U_t=-U_{qq}-U,\qquad U(0,q)=u(q)-\langle u\rangle .
$$
延拓到正时间时使用同一组反射系数。任选匹配阶数 $J$，每个固定空间阶数的导数都在整条时间轴上具有联合 $C^J$ 正则性。热方程要求 $J\ge1$，在闭半轴上成立。逐项微分由可和上界保证。

## 两处转弯

[`divided_eq`、`divided_tip`、`divided_end`](../../Migration/Carrier/EvenHeat/EvenTurns.lean) 给出一个联合连续的函数 $Q$，满足
$$
 \sin q\, Q(t,q)=U_q(t,q),\qquad Q(t,0)=U_{qq}(t,0),\qquad
 Q(t,\pi)=-U_{qq}(t,\pi).
$$
每个偶频率使用有限个奇余弦之和，因而可以直接在零点取值。该构造还保留偶对称、周期 $\pi$ 和关于 $\pi/2$ 的镜像对称。

## 接续证明

[任意角宽下的偶热解傅里叶界](../EvenGlobalSpectrum/README.zh.md)由一个有限阶系数界导出高度、斜率、二阶空间导数和两端连续商的共同估计。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.EvenHeat.EvenTurnsAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 28 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/EvenHeat/EvenTurnsAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.EvenHeat` 中 153 个声明，其中 128 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
