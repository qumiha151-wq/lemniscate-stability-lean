# 两个长周期图像已经穷尽镜面对称长周期类

对固定绝对绕数 $N>0$ 和相对应力下界 $\delta>0$，[`label_threshold`](../../SolitonClassification/Mirror/LabelThreshold.lean) 给出统一的峰值应力门槛。对超过门槛的非短周期解，把标记点反射到曲率为正的方向后，记录转角符号和标记点靠近的椭圆主轴。这两个标签就确定图像相似类。

1. [反射](../../SolitonClassification/Mirror/ConjugateData.lean)保持拐点计数、最小相对应力和非短周期条件。每个镜面对称长周期图像都有[至少一个标签](../../SolitonClassification/Mirror/CoveredMarks.lean)。
2. 从[两种极限](../ParameterLimits/README.zh.md)进入局部唯一性邻域后，同标签的两个实测初值完全一致。[`Label.same`](../../SolitonClassification/Mirror/ShapeLabel.lean)用初值唯一性推出相似。
3. 对互素的 $N,M$，以 $2M$ 计拐点，每个已构造的图像在[最短支撑周期内](../../SolitonClassification/Mirror/PacketLabels.lean)给出两个标签。[奇偶性](../../SolitonClassification/Mirror/LabelExhaustion.lean)表明两组标签合起来覆盖四种可能。

[`exhaust_long`](../../SolitonClassification/Mirror/LongExhaustion.lean) 的假设列出了这两种构造以及所需的门槛。此处的镜面对称是图像的反射对称，结论限于满足该条件的解。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Mirror.LongExhaustionAudit`。本组 11 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1363 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Mirror/LongExhaustionAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Selected.Family.Mirror` 中 832 个声明，其中 631 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
