# 闭曲线最远能移到哪里

[英文短文](Stress.tex) · [Lean 定理目录](../../Migration/Stress/Theorem.lean) · [构建步骤](README.md) · [复核记录](verification.json)

设一条光滑的平面闭浸入曲线在 $[0,S]$ 上做自由弹性流。记曲线像集为 $\Gamma_t$，以弧长为 $s$，带符号曲率为 $k$。令

$$F=k_{ss}+k^3/2,\qquad E=\tfrac12\int k^2\,ds,\qquad D=\int F^2\,ds.$$

法向速度为 $-F$。曲线可以有自交，积分按经过次数计。不限制转数、曲率符号和初始能量。

## 两个只用初值的判据

**后来的每一点都离初始曲线有多远？** 如果 $z\in\Gamma_t$，总存在 $y\in\Gamma_0$ 满足

$$|z-y|^3\le 16\,000\,000\,tE(0).$$

它约束从后来像集到初始像集的单向距离。这里可以自由选取 $y$，没有固定参数标签，也没有断言反方向的上界。如果整条曲线与初始曲线沿某个单位方向的投影间隔达到 $B L(0)$，其中 $B\ge0$，那么

$$B^3L(0)^4\le8\,000\,000\,S\,U_0,\qquad U_0=2E(0)L(0).$$

**曲线能否碰到指定位置？** 令 $d(s)=|X(0,s)-z|$。只要以下两个条件同时成立，在整个时间区间上曲线就碰不到 $z$。

$$d(s)^4\ge1\,600\,000\,S\quad(\text{所有 }s),\qquad 8\,000\,000\,S\int_{\Gamma_0}\frac{k^2}{d^3}\,ds\le1.$$

初始曲线弯得厉害的地方如果离目标很远，除以距离的三次方可以减小它的影响。这使[简单闭曲线研究稿](../Simple/README.zh.md)第 7 节能一次控制两端的急弯。常数只取足够值，未主张最优。

## 为何出现三次方

应力 $V=k^2T/2+k_sN$ 满足 $V_s=FN$。如果一段弧上应力几乎不变，那么曲率在间隔适当的两点不能同时太小。对成对的点积分，就能用弯曲能和耗散控制曲率峰值。对整条闭曲线，闭合还使应力的常向量部分对积分 $\int V\cdot T$ 没有贡献。记 $M=\max |k|$，可得

$$M^6\le24ED,\qquad \left(\int_0^S M^2\,dt\right)^3\le12S^2(E(0)^2-E(S)^2).$$

局部估计取 $u=(1+a^2|X-z|^2)^{-1/2}$。给能量和耗散各乘 $u^3$，它们的乘积正好提供控制 $(u|k|)^6$ 所需的六次方。另加一项对附近弧长的估计，就连几乎笔直的弧也能检测到。

## Lean 从哪里开始

[Flow](../../Migration/Stress/Flow.lean) 使用等速参数，固定弧长占比求时间导数，给出光滑性、周期性和曲线的速度方程。证明导出了曲率演化、能量耗散公式和两条带权积分恒等式。[精确膨胀圆](../../Migration/Stress/Round.lean)满足同一套假设，且 $R^4=1+2t$。

| 结论 | 源码 |
| --- | --- |
| 单侧弧上的两点估计 | [Pairing](../../Migration/Stress/Pairing.lean) |
| 周期消项和闭曲线估计 | [Corrector](../../Migration/Stress/Corrector.lean) · [Virial](../../Migration/Stress/Virial.lean) · [Closed](../../Migration/Stress/Closed.lean) |
| 从曲线速度推出三条平衡律 | [Conservation](../../Migration/Stress/Conservation.lean) · [Balance](../../Migration/Stress/Balance.lean) |
| 带权估计和接触判据 | [Window](../../Migration/Stress/Window.lean) · [Bending](../../Migration/Stress/Bending.lean) · [Contact](../../Migration/Stress/Contact.lean) |
| 两个时间尺度和距离权重 | [Propagation](../../Migration/Stress/Propagation.lean) · [Radius](../../Migration/Stress/Radius.lean) · [Radial](../../Migration/Stress/Radial.lean) |
| 距离、避点、曲率和迁移时间 | [Displacement](../../Migration/Stress/Displacement.lean) |

独立编译 21 个模块，逐项检查 51 个主要声明的公理依赖，并对该命名空间的 596 项声明作[公理审计](../../Migration/Stress/AxiomAudit.lean)。只用 Lean 标准公理。

结果预设给定区间上有上述光滑自由流。整体存在性、从任意参数到等速参数的转换、非零长度惩罚以及研究稿的完整迁移构造各有独立的证明任务。
