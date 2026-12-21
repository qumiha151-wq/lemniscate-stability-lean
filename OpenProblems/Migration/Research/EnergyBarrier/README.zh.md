# 平稳波恰好达到角宽屏障

考虑零转角的周期曲线。设每周期位移为 $(P,0)$，$P>0$，能量为 $E=\tfrac12\int k^2\,ds$，角宽为 $d$。用

$$
 B(D)=2\left(\int_{-D/2}^{D/2}\sqrt{\cos r}\,dr\right)^2,\qquad 0\le D\le\pi .
$$

[`Slice.barrier_bound`](../../Migration/Carrier/StationaryBarrier.lean) 证明只要 $d\le\pi$ 就有 $B(d)\le PE$。允许[任意正的参数速度](../../Migration/Carrier/PeriodicSlice.lean)。对于显式平稳波，周期位移为 $p_0$，应力常数为 $C$，[等号](../../Migration/Carrier/SharpBarrier.lean)为 $B(\pi)=Cp_0^2$。因此沿[已选定的负特征方向](../GraphEnergy/README.zh.md)作小的正扰动后，角宽和能量都严格低于临界值。

## 为何要计算两次角度变化

记切线角的最大值和最小值的中点为 $\alpha$。对于任何周期原函数，一个周期的总变差至少是任意两个函数值之差的两倍。[两次遍历估计](../../Migration/Carrier/PeriodicVariation.lean)只用积分单调性，允许中途反复折返。应用于 $\theta$ 及 $\sqrt{\cos}$ 的原函数复合 $\theta-\alpha$，得到

$$
 4d^2\le 2EL,\qquad
 B(d)\le \tfrac12\left(\int |k|\sqrt{\cos(\theta-\alpha)}\,ds\right)^2
 \le E P\cos\alpha\le EP.
$$

中间一步使用[带速度权的柯西不等式](../../Migration/Carrier/ArcIntegral.lean)与[位移投影](../../Migration/Carrier/AngularProjection.lean)。

## 同一个阈值控制以后所有时刻

[`Slice.Path.trapped`](../../Migration/Carrier/Trapping.lean) 假设位移固定、角宽连续、能量不超过初值。若 $d(0)<\pi$ 且 $PE(0)<B(\pi)$，则存在唯一 $D\in[0,\pi)$ 满足 $B(D)=PE(0)$，并且

$$
 d(t)\le D,\qquad L(t)\le P/\cos(D/2),\qquad t\ge 0.
$$

若角宽能到达 $\pi$，介值定理就会给出与严格能量条件矛盾的时刻。余下结论来自[阈值函数的严格单调性](../../Migration/Carrier/BarrierProfile.lean)。这项命题控制给定演化的几何量，演化的构造另需证明。

## 接续证明

[全周期耗散下界与拉直](../Straightening/README.zh.md)用光滑符号近似直接处理整个周期，定量控制能量、长度和切向量。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.EnergyBarrierAudit`。本组 10 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 80 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/EnergyBarrierAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier` 中 906 个声明，其中 697 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
