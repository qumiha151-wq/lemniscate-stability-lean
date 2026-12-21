# 反射轴上左端点的高度趋于 1

[`Motion.System.Evolution.height_limit`](../../LengthGrowth/TwoEnds/OuterHeight.lean) 给出归一化坐标中左端点 $(0,h(\tau))$ 的极限。这个结论适用于任意指定的整数转数，使用构造光滑解时选定的同一条反射轴。

## 从端点力确定高度

左端点切线水平，归一化高度满足

$$
 h'+\frac12 h=-F,\qquad F=k_{ss}+\frac12 k^3 .
$$

[端点估计](../../LengthGrowth/TwoEnds/OuterDecay.lean)给出 $|k+1|\le e^{-\eta\tau}/500$。[单位区间的迹估计](../../LengthGrowth/TwoEnds/OuterObservation.lean)和[左臂坐标](../../LengthGrowth/TwoEnds/OuterPanel.lean)给出对几乎处处的时间成立的界

$$
 |k_{ss}|\le e^{-\eta\tau}\bigl(\|v_2(\tau)\|_2+\|v_3(\tau)\|_2\bigr),
$$

其中 $v_2,v_3$ 是加权扰动的二阶和三阶空间导数。[端点等式](../../LengthGrowth/TwoEnds/OuterSection.lean)把弱导数的连续代表与光滑解的端点值联系起来。左臂取反向坐标，二阶曲率导数在此带负号。两项范数都是时间平方可积的，故由柯西不等式得 $F+1/2$ 在时间上[绝对可积](../../LengthGrowth/TwoEnds/OuterForce.lean)。

## 收敛

直接积分高度方程即可。初值项按指数衰减，其余误差为 $F+1/2$ 与指数核的卷积，由[支配收敛](../../LengthGrowth/TwoEnds/ExponentialMemory.lean)趋于零，因而 $h(\tau)\to1$。这个证明只需要端点力误差的积分控制。

## 接续证明

[中心与全弧位置](../ArcDisk/README.zh.md)给出随弧长线性增长的误差界和统一圆盘界。

## 复核

在 [LengthGrowth](../../) 运行 `lake build LengthGrowth.TwoEnds.OuterHeightAudit`。本组 9 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1233 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/TwoEnds/OuterHeightAudit.lean)覆盖本次导入的 `LengthGrowth.TwoEnds` 中 4180 个声明，其中 2938 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
