# 记录应力方向的返回映射

比较相隔若干圈的两点，需要知道应力方向在平面中转过多少角。这里把原来三个约化变量 $(x,y,w)$ 扩充为 $(x,y,w,\psi)$，其中 $\psi$ 连续取实数值。

[`Ready.unipotent`](../../SolitonClassification/Sheets/LiftedShear.lean) 证明，对任意正轴比和任意整数个半圈，极限返回映射在初始状态方向的导数 $A$ 满足

$$(A-I)^3=0.$$

角度终值可以减去已知的半圈转角，导数不变。这就给出了[分数波位移](../FractionalStep/README.zh.md)和[二阶中点公式](../HalfWave/README.zh.md)中使用的线性条件。

## 为什么三次就够

1. [`shear_seed`](../../SolitonClassification/Sheets/CircularShear.lean) 把三个约化变量的平方为零恒等式延伸到轴比等于 1 的情形。光滑端点映射在附近的轴比上共同定义，因此可以对导数取极限。
2. [`Ready.reduced` 和 `Ready.column`](../../SolitonClassification/Sheets/LiftedDerivative.lean) 说明前三个变量不受角度常数平移影响，纯角度扰动在返回后保持不变。
3. 所以 $(A-I)^2$ 的像至多只含角度分量，再作用一次 $A-I$ 即得到零。这里无需计算角度对其余三个变量的全部偏导数。

## 回到微分方程

[取样与平均](../../SolitonClassification/Sheets/ReadFrame.lean)允许在任意固定相位开始。[`prepare`](../../SolitonClassification/Sheets/LiftedMaps.lean) 给出光滑的端点映射，适用于充分多的振荡。[`spin_end`](../../SolitonClassification/Sheets/SpinningModel.lean) 给出极限轨道的实数角度增量。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Sheets.LiftedReturnAudit`。本组 12 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1461 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Sheets/LiftedReturnAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Selected.Family.Sheets` 中 80 个声明，其中 54 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
