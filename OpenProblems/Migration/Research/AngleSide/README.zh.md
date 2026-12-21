# 负特征函数使真实曲线的角宽减小

取[平稳波](../StationaryWave/README.zh.md) $\gamma$、单位法向 $N$，以及任意实值 $C^4$ 周期函数 $v$。沿法向作扰动

$$
 \gamma_t(s)=\gamma(s)+t\,v(s)N(s).
$$

角宽 $d(t)$ 是一个周期内连续切线角的最大值与最小值之差。[`Jet.width_d`](../../Migration/Carrier/GraphWidth.lean) 证明

$$
 d(0)=\pi,\qquad d'(0)=v'(\pi)-v'(0).
$$

因此，取上一步[唯一选定的负特征函数](../GroundMode/README.zh.md)时，所有充分小的 $t>0$ 都给出 $d(t)<\pi$。[`Jet.decreasing_side` 与 `Jet.oriented_ground`](../../Migration/Carrier/WidthSide.lean) 同时验证曲线光滑正则、每周期的水平位移不变、切线角有连续周期提升。

## 怎样处理两个端点

[求导](../../Migration/Carrier/NormalGraph.lean)给出 $\gamma_t'=aT+bN$，其中 $a=1-tkv$，$b=tv'$。小扰动下 $a>0$，所以[切线角](../../Migration/Carrier/GraphTangent.lean)可取

$$
 \theta_t=\theta+\arctan(b/a).
$$

将角宽写成紧集 $[0,2\pi]^2$ 上 $\theta_t(s)-\theta_t(r)$ 的最大值。[平稳波的最大角](../../Migration/Carrier/AngleExtremes.lean)只在 $s=\pi$ 取到，最小角在 $r=0,2\pi$ 都取到。周期性保证这两个端点的一阶变化相同。

[一般的极值求导定理](../../Migration/Carrier/PeakDerivative.lean)允许多个最大点。若扰动为 $f(x)+t g(t,x)$，在每个零时刻的最大点有相同的 $g(0,x)$，且 $f$ 连续、$g$ 在整个零时刻截面连续，则最大值可导，导数就是这个共同值。证明在最大点附近控制 $g$，其他点利用严格的高度差，再用紧性统一邻域。它也适用于有同样一阶变化的更一般[角度扰动](../../Migration/Carrier/WidthDerivative.lean)。

## 接续证明

[弯曲能量的二阶变化](../GraphEnergy/README.zh.md)计算真实曲线的二阶能量变化，并在同一扰动上同时降低角宽和能量。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.AngleSideAudit`。本组 10 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 62 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/AngleSideAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier` 中 654 个声明，其中 519 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
