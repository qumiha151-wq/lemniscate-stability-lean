# 由两个主场恢复全部通量

[`Chart.Sound.flux_eq` 和 `Chart.Sound.interior`](../../Migration/Carrier/MaterialPhase/AutomaticFlux.lean) 从角度方程及其基本可微性、正性和转弯商连续性出发。只需高度 $y$ 和应变 $b$ 在 $t<0$ 联合光滑，且 $b$ 对角度为 $2\pi$ 周期。

## 积分常数由转弯点决定

由于 $m_t=I_q$，沿角度积分可确定通量至多差一个时间函数。利用[转弯点恒等式](../TurnRegularity/README.zh.md)，有
$$
 I(t,0)=3m(t,0)b_q(t,0).
$$
于是
$$
 I(t,q)=\int_0^q m_t(t,x)\,dx+3m(t,0)b_q(t,0).
$$
右端的联合光滑性只依赖 $y,b$。这里从基本方程保留了 $I$ 关于角度的可微性。

## 周期也由方程推出

在 $\sin q\ne0$ 处，用 $(b-a)/\sin q$ 恢复商。在转弯点用 $I/m=3b_q$，两处都从 $b,b_q,m$ 的周期性推出通量周期性。因此可以直接使用[收缩历史定理](../ShrinkingHistory/README.zh.md)，无需另外给出通量联合光滑或周期的证明。

## 接续证明

[具体修正方程如何给出收缩历史](../CorrectedHistory/README.zh.md)利用热解的绝对收敛和奇偶性，验证背景单点界并接入加权修正方程。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.MaterialPhase.AutomaticFluxAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1022 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/MaterialPhase/AutomaticFluxAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.MaterialPhase` 中 263 个声明，其中 213 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
