# 指定转数的初始闭合误差

[`closure_bound`](../../LengthGrowth/TwoEnds/SmallClosure.lean) 证明[第三部分第三节](../RotatingFront/AllTurning.md)的式 (5)。对充分大的 $R$，只要 $M,L\in[R/2,2R]$ 且 $L-M=n\pi$，两端独立截断的剖面就满足

$$
\max\left\{\left|\theta(L)-\theta(-M)-n\pi\right|,
\left|Q(L)-\cos(n\pi)Q(-M)\right|\right\}
\le 2e^{-R/256}.
$$

这里 $\theta(s)=\int_0^s k$，$Q$ 是以中心为原点时位置向量在终点切向上的投影。阈值与窗口内的整数 $n$ 无关。每个固定整数最终都可取 $M=R-n\pi/2$ 和 $L=R+n\pi/2$。

## 两个符号和一个公共区间

- [有向积分](../../LengthGrowth/TwoEnds/SignedClosure.lean)把左半弧改写成曲率 $-k(-x)$ 的正区间。弯角不变，投影反号。[截断的两个读数](../../LengthGrowth/TwoEnds/SeedReadings.lean)因而可以复用右侧公式。
- [公共积分区间](../../LengthGrowth/TwoEnds/CommonInterval.lean)把两段都延长到 $2R$。延长部分的曲率恰为 1，积分之差就是长度之差。两个角度相对同一剖面的误差由指数尾控制，无需分别估计渐近常数。
- [曲线重构](../../LengthGrowth/TwoEnds/SignedCurve.lean)允许任选中心和初始角。[反射轴等价定理](../../LengthGrowth/TwoEnds/AxisCondition.lean)说明两个误差同时为零等价于切角差正确且两个端点落在同一条反射轴上。
- [法向投影公式](../../LengthGrowth/TwoEnds/NormalProjection.lean)用分部积分处理有向区间，在两侧都把投影的变分积分化为一个带权积分。

式 (5) 控制未经修正的初始数据。精确达到零误差和在演化中保持几何闭合是不同的证明步骤。

## 接续证明

[精确修正](../ExactClosure/README.zh.md)在右侧单独消去两个非线性闭合误差。

## 复核

在 [LengthGrowth](../../) 运行 `lake build LengthGrowth.TwoEnds.CommonAxisAudit`。本组 8 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 781 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/TwoEnds/CommonAxisAudit.lean)覆盖本次导入的 `LengthGrowth` 中 8479 个声明，其中 6352 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
