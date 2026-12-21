# 余弦读数的正时间演化方程

[`System.Evolution.differentiate`](../../LengthGrowth/TwoEnds/LowMoments.lean) 证明，对任意满足 $\sin\xi=0$ 的实数 $\xi$，[两臂合成的余弦读数](../CosineGrid/README.zh.md)在**每个正时间**都有连续的时间导数。零频率也包括在内。

## 只用低阶量的公式

仍以 $u$ 为向外参数，$d$ 为总长，$m$ 为左臂长度，$\varepsilon=\pm1$。单臂曲率为 $h$，弧长导数为 $p$，记 $\kappa=\varepsilon\xi/d$，$c=\cos(\xi Z)$，$b=\sin(\xi Z)$。令 $G$ 为单臂向外的原函数，$g=G-\varepsilon(m'-Zd')$。则

$$
\frac{d}{dt}\sum_{\varepsilon}\int_0^1 h Z_u c\,du =
\sum_{\varepsilon}\int_0^1 Z_u\left[
   (-\kappa^4 h+2hp^2-\tfrac12 h^5+\tfrac12 h+gp)c
     -\tfrac52\kappa h^2 p b\right]\,du .
$$

[原函数的连续表示](../../LengthGrowth/TwoEnds/FluxRepresentation.lean)只用 $h,p$ 和一次空间积分。[右侧的连续性](../../LengthGrowth/TwoEnds/ReducedRate.lean)由此直接得到。

## 边界项为何消失

[导数链缩放](../../LengthGrowth/TwoEnds/ScaleTower.lean)与[固定参数的方程](../../LengthGrowth/TwoEnds/UnitSection.lean)允许在几乎每个时间截面上分部积分。若 $q=D^2h,r=D^3h$，其中 $D$ 是向外弧长求导，则四阶和二阶项合成的[边界原函数](../../LengthGrowth/TwoEnds/GreenFlux.lean)是

$$
 -rc-\kappa qb+\kappa^2pc+\kappa^3hb-\tfrac52 h^2pc.
$$

把它乘 $\varepsilon/d$，再加坐标移动项 $Z_tch$，就得到[完整的边界表达式](../../LengthGrowth/TwoEnds/BoundaryChain.lean)。[三角因子的导数](../../LengthGrowth/TwoEnds/WaveRows.lean)与[速度抵消](../../LengthGrowth/TwoEnds/InteriorFlux.lean)给出上面的低阶积分。[外端项](../../LengthGrowth/TwoEnds/GridBoundary.lean)由 $p=r=Z_t=b=0$ 消失。中心由[四个迹的符号](../ArmSections/README.zh.md)及 $Z_t$ 的一致性相消。

最后，时间弱导数等于一个连续函数，故余弦读数在正时间处可逐点求导。整个推导不需要对随时间变化的逆坐标求四阶导数。

## 接续证明

[整段曲率的余弦系数方程](../NeumannModes/README.zh.md)在同一个单位区间上分离四阶衰减与两个低阶源项。

## 复核

在 [LengthGrowth](../../) 运行 `lake build LengthGrowth.TwoEnds.CosineEvolutionAudit`。本组 11 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1102 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/TwoEnds/CosineEvolutionAudit.lean)覆盖本次导入的 `LengthGrowth.TwoEnds` 中 3436 个声明，其中 2381 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
