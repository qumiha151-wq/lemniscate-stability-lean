# 椭圆的位置公式与一致收敛区间

固定极限轴比 $a\in(0,1)$，令 $A_j=\sqrt{\max |S_j|}$。在反射构造的相位参数 $s$ 中，$s$ 每增加 $2$ 走过一个支撑周期，实际弧长由 $l_j(s)$ 给出。取反射端点为原点参数，选好平面方向，考察位置

$$
Y_j(s)=X_j(l_j(s))/A_j .
$$

[`local_limit`](../../SolitonClassification/Reflection/GrowingWindows.lean) 证明了它在每个紧区间上一致收敛到

$$
E_a(s)=D\bigl(\sin\xi,-a\cos\xi\bigr),\qquad
\frac{(1+a^2)\xi+(1-a^2)\sin\xi\cos\xi}{2\omega_0}
=\frac{\pi(1+a^2)}{4\omega_0}s.
$$

这里 $D=3\omega_0=\sqrt{3\gamma}$。右侧所定义的相位时钟严格递增，故 $\xi$ 唯一。该式直接识别了半轴 $D$ 和 $Da$。参数 $s$ 与弧长通常不成正比。按[实际缩放弧长换参](../ArcEllipse/README.zh.md)后仍在有界区间上一致收敛。

## 可以看多长的区间

- 对[任意内点应力比的构造](../AllRatios/README.zh.md)，只要 $n_j/j^2\to0$，在 $|s|\le1+2n_j$ 上仍有[一致收敛](../../SolitonClassification/Reflection/Subquadratic.lean)。
- 对[每次支撑返回精确转过半圈的嵌入族](../FirstReturn/README.zh.md)，[`half_fit`](../../SolitonClassification/Reflection/ExactWindow.lean) 证明在整条实轴上一致收敛。

整条曲线在平面中的点集可能有不同极限，见[完整周期的两个极限](../WholeImages/README.zh.md)。

## 误差为什么可控

[坐标恒等式](../../SolitonClassification/Reflection/EllipseImage.lean)把应力随动坐标写回平面。[实际峰值归一化](../../SolitonClassification/Reflection/TrueScale.lean)和[紧参数族](../../SolitonClassification/Reflection/QuarterWindow.lean)给出四分之一段上的一致收敛。一次反射得到 $[-1,1]$。记实际支撑转角为 $\alpha_j$，误差为 $e_j(s)=|Y_j(s)-E_a(s)|$。一次支撑返回后两点分别旋转 $\alpha_j$ 和 $\pi$，于是

$$
|e_j(s+2)-e_j(s)|\le D|e^{i\alpha_j}+1|\le D|\alpha_j-\pi|.
$$

[第一步](../../SolitonClassification/Reflection/OneLapWindow.lean)只用旋转保距和 $|E_a(s)|\le D$。[第二步](../../SolitonClassification/Reflection/UnitSpeedEstimate.lean)来自单位圆的弦长估计。逐次相加并用 $j^2(\alpha_j/\pi-1)$ 收敛即可。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Reflection.EllipseImageAudit`。本组 14 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1198 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Reflection/EllipseImageAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Selected.Family.Reflection.Oval` 中 79 个声明，其中 72 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
