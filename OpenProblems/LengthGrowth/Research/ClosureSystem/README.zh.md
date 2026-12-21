# 同时求解双侧受迫项和两项初始约束

[`Closing.uniform_closing`](../../LengthGrowth/TwoEnds/UniformClosing.lean) 给出[第 3 节](../RotatingFront/AllTurning.md)中联合线性系统的解。对任意足够大的右长 $l$、左长 $m$，只需 $m\le4l$。这覆盖 $l=R+n\pi/2$、$m=R-n\pi/2$、$|n\pi|\le R$。常数与整数 $n$ 无关。

## 两个校正系数

设 $S$ 是双端参考方程的右逆，$Bf=\beta(Sf)(0)$ 是[初始读数](../../LengthGrowth/TwoEnds/InitialResponse.lean)。在右侧平坦部分选取两个光滑函数，分别给出初始读数 $(1,c)$ 和 $(0,1)$，其中 $c$ 来自右端的位置。取系数 $z_1$ 和 $z_2-cz_1$，两项增量就[恰好等于](../../LengthGrowth/TwoEnds/TwoReadings.lean) $z$。

令 $Fz$ 是这两个校正项产生的右侧加权残差，在左侧补零。由[残差界](../../LengthGrowth/TwoEnds/TailControls.lean)与初始迹估计，存在常数 $A,B_0$ 满足

$$
\|F\|\le A/(l\sqrt l),\qquad \|B\|\le B_0\sqrt l.
$$

## 联合系统

给定两侧输入 $g$ 与目标读数 $h$，求 $f+Fz=g$ 和 $Bf+z=h$。消去 $f$ 后只需反演 $I-BF$。当 $l\ge2AB_0$ 时，$\|BF\|\le1/2$。[有界线性解](../../LengthGrowth/TwoEnds/ClosingSystem.lean)满足

$$
\|f\|+\frac{|z|}{\sqrt l}\le
(2+2B_0)\|g\|+(2+2A)\frac{|h|}{\sqrt l}.
$$

[空间导数与中心迹](../ControlFields/README.zh.md)给出校正项在时空函数空间中的实现及其空间边界条件。

## 复核

在 [LengthGrowth](../../) 运行 `lake build LengthGrowth.TwoEnds.ClosureSystemAudit`。本组 9 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 928 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/TwoEnds/ClosureSystemAudit.lean)覆盖本次导入的 `LengthGrowth.TwoEnds` 中 1719 个声明，其中 1221 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
