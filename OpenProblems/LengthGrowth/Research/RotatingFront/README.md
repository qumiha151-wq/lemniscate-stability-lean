# 长度增长问题的证明进展

目标是构造闭合自由弹性流，使长度与 $t^{1/4}\log t$ 同阶。这里集中记录旋转轮廓方法。完整的数学论证见[零转数研究稿](LogarithmicClosedFlow.md)、[任意转数研究稿](AllTurning.md)和[合并稿](LogarithmicGrowth.tex)。**闭曲线的长期存在和增长结论尚未全部通过 Lean 验证。**

| 已核验的结果 | 解析思路 | Lean 入口 |
| --- | --- | --- |
| 旋转轮廓存在，有三个简单拐点 | [用 64 段有限数据验证轮廓](BalancedFront.md) | [ShortBalanced](../../LengthGrowth/ActualFlow/ShortBalanced.lean) |
| 全实线上的非周期浸入解 | [从位置到法向速度](RotatingImmersion.md) | [ShortImmersion](../../LengthGrowth/ActualFlow/ShortImmersion.lean) |
| 定态方程与任意阶衰减 | [沿常微分方程求导](StationaryFront.md) | [ShortLocalization](../../LengthGrowth/ActualFlow/ShortLocalization.lean) |
| 半轴线性化的紧性 | [平方可积的泛函族](CompactPerturbation.md) | [RowsPerturbation](../../LengthGrowth/ActualFlow/RowsPerturbation.lean) |
| 远场算子的逆及高频估计 | [能量估计和三个指数函数](ExponentialResolvent.md) | [RowsFar](../../LengthGrowth/ActualFlow/RowsFar.lean) |
| 整条竖线上的预解估计 | [一个解析行列式](ResolventLines.md) | [RowsLine](../../LengthGrowth/ActualFlow/RowsLine.lean) |
| 固定半轴上线性演化的实值加权右逆 | [时间方向的傅里叶反演](WeightedInverse.md) | [RowsMaximal](../../LengthGrowth/ActualFlow/RowsMaximal.lean) |
| 两个显式几何修正及条件性联合右逆 | [精确的积分恒等式](ExactClosure.md) | [CorrectorJoint](../../LengthGrowth/ActualFlow/CorrectorJoint.lean) |

最后一项用于替换两份早期研究稿中的辅助初值演化。它只处理闭合条件。还需完成移动区间上的截断、迹估计和一般外力的右逆，把修正应用到实际算子，再核验非线性求解、几何重建和长期长度估计。任意转数的中心区域还需处理全实线的线性化。

## 复核

[项目入口](../../LengthGrowth.lean)导入各阶段的 Lean 证明。[公理审计](../../LengthGrowth/AxiomAudit.lean)检查项目声明只依赖命题外延、经典选择和商类型的标准公理。可在 LengthGrowth 项目根目录使用固定的工具链和依赖运行 `lake build LengthGrowth.AxiomAudit`。各阶段的核验记录反映相应提交时的状态。
