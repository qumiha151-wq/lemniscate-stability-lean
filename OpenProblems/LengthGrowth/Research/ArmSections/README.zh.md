# 两臂的四阶空间导数与中心匹配

[`System.Evolution.sections`](../../LengthGrowth/TwoEnds/PairedSections.lean) 对[移动坐标演化](../MovingEvolution/README.zh.md)的两个分支，在**同一个几乎处处的时间集**上给出全部导数、边界条件和方程。这是研究稿第 5 节中对最高阶项分部积分所需的正则性。

## 导数如何读取

记单臂参考坐标为 $x$，弧长坐标为 $s$，$J=s_x$，$D=J^{-1}\partial_x$。对于向外读取的曲率 $H$，令 $H_i=D^i H$。每侧 $H_0,\ldots,H_3$ 在闭区间上绝对连续，满足

$$
 \partial_x H_i=JH_{i+1}\qquad(0\le i<4)
$$

几乎处处成立。由此可以逐次使用微积分基本定理，第四行只需以可积函数出现。

* [实部原函数](../../LengthGrowth/TwoEnds/ArcLink.lean)和[截面代表](../../LengthGrowth/TwoEnds/ArcRows.lean)把弱导数与已有的连续低阶代表对齐。
* [坐标的微积分](../../LengthGrowth/TwoEnds/ArcCalculus.lean)和[弧长求导](../../LengthGrowth/TwoEnds/ArcPowers.lean)证明非仿射坐标下的三个高阶公式。
* [导数链与端点](../../LengthGrowth/TwoEnds/ArcTower.lean)和[截面方程](../../LengthGrowth/TwoEnds/ArcDynamics.lean)将这些导数放回曲率方程。

## 两侧的符号

两外端均有 $H_1=H_3=0$。在中心，向外读取的两臂满足

$$
 H_{+,i}(0)=(-1)^{i+1}H_{-,i}(0),\qquad 0\le i\le3.
$$

换成从左到右的统一方向后，四个迹逐项相等。这样两次或四次分部积分时中心边界项可以成对消去。

## 接续证明

[移动加权积分](../ArmMoments/README.zh.md)说明如何在固定区间上读取时间弱导数。

## 复核

在 [LengthGrowth](../../) 运行 `lake build LengthGrowth.TwoEnds.ArmSectionsAudit`。本组 8 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1076 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/TwoEnds/ArmSectionsAudit.lean)覆盖本次导入的 `LengthGrowth.TwoEnds` 中 3152 个声明，其中 2209 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
