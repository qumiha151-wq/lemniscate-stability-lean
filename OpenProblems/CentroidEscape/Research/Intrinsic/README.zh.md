# 两个观测点就能证明质心逃逸

[五页中文导读源码](Guide.zh.tex) · [十页英文证明](Intrinsic.tex) · [Lean 最终结论](../../CentroidEscape/Intrinsic/Solution.lean) · [核验记录](verification.json)

[Miura 与 Wheeler 第 1.2 节](https://arxiv.org/abs/2404.12619v3)问，自由弹性闭曲线的质心能否发散。这里证明存在一条光滑浸入、速度纯法向的解，按弧长算出的质心横坐标是

$$
 X_{\rm cm}(t)=c(1+4t)^{1/4},\qquad c>1/60,\quad t\ge0.
$$

## 一条通用的几何不等式

沿单位速度的曲线，任意固定方向的投影 $x$ 都满足 $|x(s)-x(t)|\le |s-t|$。只要起点和弧长 $h$ 处的投影都至少为 $m$，就有

$$
 \frac1L\int_0^L x(s)\,ds\ge m-\frac{h^2}{4L}-\frac{(L-h)^2}{2L}.
$$

把 $m=1.35$、$h/L=35/64$、$0<L\le7.5$ 代进去，右端大于 $1/60$。把半段曲线沿水平轴反射，平均值不变。整条曲线以原点为中心膨胀，质心也随之远离原点。

## 哪些步骤需要计算

| 步骤 | 方法 | 对应文件 |
|---|---|---|
| 从两个点到质心 | 积分两条斜率为正负一的直线 | [两点不等式](../../CentroidEscape/Intrinsic/TwoPoints.lean) |
| 从误差到精确闭合 | 抵消坐标轴旋转，用一次平方积分估计增长，再用压缩映射定理 | [加权二次型](../../CentroidEscape/Intrinsic/Metric.lean) · [闭合](../../CentroidEscape/Intrinsic/Closing.lean) |
| 确认存在合适的半段曲线 | 每个量用一个覆盖全区间的多项式，整数核验残差、端点和观测值 | [系数](../../CentroidEscape/Intrinsic/Coefficients.lean) · [核验](../../CentroidEscape/Intrinsic/Anchors.lean) |
| 从曲线到原始流方程 | 反射、周期延拓、消掉切向速度，并证明时空联合光滑 | [恢复曲线](../../CentroidEscape/Intrinsic/Reconstruction.lean) · [演化方程](../../CentroidEscape/Intrinsic/Flow.lean) |

原来三条各 24 段的证明对它构造的解给出了 $0.5048248661035<c<0.5048248661036$。这里用较粗下界解决发散问题，两条构造之间没有使用等同性假设。整条曲线从一个半平面迁移到另一个半平面是单独的问题。

## 怎样复查

在含有 `lakefile.lean` 的质心项目目录运行

```sh
lake exe cache get
lake build CentroidEscape.Intrinsic.AxiomAudit
```

共 40 个 Lean 模块，包括 29 个本次新增的模块和 11 个共用的几何与正则性模块。两次编译使用互相独立的项目缓存。审计覆盖本次导入的 CentroidEscape 命名空间下 1,097 个声明，只允许标准公理。有限计算由 Lean 内核完成。

[核对源码](verify_sources.py)和[直接卷积验算](check_integers.py)只需要 Python 3.10 或以上版本。[重建候选多项式](regenerate.py)另外需要 python-flint。三份程序供独立复查，Lean 编译不调用它们。
