# 曲率加权中心与共同圆盘

[自由流的迁移问题](../../README.md) · [单圈估计](../Research/TurnCenter/TurnCenterProjection.md) · [多圈估计](../Research/TurnCenter/TurnWidthDisk.md)

这个子项目把迁移问题中的圆盘判据接到长度项目的实际自由弹性流。证明按下表的顺序组织。表中每项列出 Lean 定理、输入条件和公理检查。

| 步骤 | 结论 |
| --- | --- |
| [平均曲率与力](Research/CurvatureForceTest/README.zh.md) | 在实际闭曲线上消去三次矩，给出单圈与多圈所用的两个下界。 |
| [力的投影与速度](Research/SignedMobility/README.zh.md) | 控制曲率中心的速度积分，恢复弧长尺度。 |
| [多圈的共同圆盘](Research/ManyTurnDisk/README.zh.md) | 从实际自由弹性流推出圆盘包含，覆盖绝对转数至少为 2 和至少为 81 的两档余量。 |
| [一圈的共同圆盘](Research/OneTurnDisk/README.zh.md) | 转数为正负一，允许从任一余量至多为 12 的时刻开始。 |

在本目录运行 `lake build` 可编译这个子项目。它通过相对路径引用 [Migration](../lakefile.lean) 和 [LengthGrowth](../../LengthGrowth/lakefile.lean)。
