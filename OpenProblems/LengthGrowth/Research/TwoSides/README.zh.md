# 双端非对称扰动仍恰有三个简单零点

[`robust_three`](../../LengthGrowth/Inflections/RobustThree.lean) 给出一个满足全部旋转剖面条件的 $U$。左右长度 $M,L$ 独立选取，只要求 $M,L\ge48$。若可微函数 $f$ 满足

$$
\sup_{[-M,L]}|f-U|\le 1/100,\qquad
\sup_{[-48,48]}|f'-U'|\le 1/100 ,
$$

则 $f$ 在 $[-M,L]$ 恰有三个零点。全部位于 $(-48,48)$，斜率符号依次为正、负、正，每个零点都满足 $|f'|>9/800$。允许 $f(0)\ne0$，也允许左右两段有不同的扰动。无需控制远端的斜率。

## 证明

[原剖面的分离不等式](../ProfileZeros/README.zh.md)在右侧核心区给出 $A U'+B U>1/4$，其中 $|A|,|B|\le8$，且 $A$ 随弧长单调不减。

- [切分点](../../LengthGrowth/Inflections/CutLevel.lean)取在 $A(\delta)=0$，必有 $0<\delta<48$。此处 $|U(\delta)|>1/32$。从原点到切分点，任何零点只能向下穿过，故 $U$ [在切分点严格小于](../../LengthGrowth/Inflections/NegativeCut.lean) $-1/32$。
- 于是 $f(-\delta)>0>f(\delta)$。对左半段应用同一估计时取 $-f(-s)$。[中间闭区间内的零点](../../LengthGrowth/Inflections/ThreeMoving.lean)都向下穿过，所以只有一个。两外段上各有一个[向上穿过的零点](../../LengthGrowth/Inflections/FirstReturn.lean)。[合并三段](../../LengthGrowth/Inflections/TwoSides.lean)即得计数。
- 在扰动零点，$A f'>1/4-8/100-8/100=9/100$。再除以系数的绝对值上界便得[统一横截下界](../../LengthGrowth/Inflections/SlopeGap.lean)。两端远离零由剖面的尾部界保证。

这解决了[一般转数文稿第六节](../RotatingFront/AllTurning.md)的零点稳定性步骤。应用到具体转数还需构造满足上述估计的双端演化。

## 接续证明

[反射后的六个简单零点](../DoubleCount/README.zh.md)处理两端分别截断、弧坐标变换和材料重标记。

## 复核

在 [LengthGrowth](../../) 运行 `lake build LengthGrowth.Inflections.TwoSidesAudit`。本组 8 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 249 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/Inflections/TwoSidesAudit.lean)覆盖本次导入的 `LengthGrowth` 中 3613 个声明，其中 2678 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
