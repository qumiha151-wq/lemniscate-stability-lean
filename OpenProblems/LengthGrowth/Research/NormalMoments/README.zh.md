# 局部相位平均和法向二次矩

[长弦目录](../LongChords/README.zh.md) · [原稿式 (8) 至 (10)](../LongChords/MacroscopicPhase.md) · [最终证明](../../LengthGrowth/LongChords/NormalMoments.lean)

考虑耗散有共同上界的一列切片，频率尺度 $\epsilon_j\to 0$，正则化质量 $m_j\to m$，$\sqrt{S_j}$ 一致趋于正函数 $R$。记 $x=e/S$、$w=p/S$。

## 三个周期原函数

[`CenteredModes`](../../LengthGrowth/LongChords/CenteredModes.lean) 沿 $U'=V,\ V'=-U^3/2$ 给出三个导数。第一项由 $b$ 的周期平均定义得到，另两项直接计算。

| 被积函数 | 周期原函数 |
| --- | --- |
| $x-b$ | $\int_0^\phi (U^2/2-b)$ |
| $x^2-1/3$ | $-UV/3$ |
| $xw$ | $U^3/6$ |

[`SubarcModes`](../../LengthGrowth/LongChords/SubarcModes.lean) 把这三个恒等式带回材料曲线。对任意子弧，原函数的端点差有一致界，实际相位速度的误差由力的绝对值积分控制。

## 从子弧到空间测试

[`SpatialAverages`](../../LengthGrowth/LongChords/SpatialAverages.lean) 用分部积分和多项式逼近把原函数估计转成连续空间测试。[`MovingTests`](../../LengthGrowth/LongChords/MovingTests.lean) 中的 `Average.Law` 允许各切片上的测试函数随序列一致收敛。

[`NormalMoments`](../../LengthGrowth/LongChords/NormalMoments.lean) 的 `Slices.density_law` 从精确关系 $g_j(e_j+\epsilon_j^2)=m_j$ 得到极限密度 $g_*=m/(bR^2)$。`Slices.second`、`Slices.cross` 和 `Slices.other` 给出

$$
g_j x_j^2 \rightharpoonup g_*/3,\qquad
g_j x_j w_j \rightharpoonup 0,\qquad
g_j w_j^2 \rightharpoonup 2g_*/3.
$$

这些是原稿中计算耗散下界用到的切片平均值。时间上出现耗散集中的部分须另行处理。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.NormalMomentsAudit`。本组 6 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 268 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/NormalMomentsAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords` 中 3093 个声明，其中 2174 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
