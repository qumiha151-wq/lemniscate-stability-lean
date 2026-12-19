# 双扭线之上的严格能隙

[中文导读源码](Guide.zh.tex) · [英文证明](Third.tex) · [Lean 主定理](../../SolitonClassification/Third/Theorem.lean) · [复核记录](verification.json)

把所有闭合自相似解放在一起，考虑 $U=L\int k^2\,ds$。保留重复遍历，允许任意转数和旋转。第三个不同的能级 $U_3$ 确实存在，满足

$$36\pi<U_3\le16\pi^2.$$

[前两个能级](../../SolitonClassification/Minimum/Theorem.lean)是一次覆盖圆的 $4\pi^2$ 和一次覆盖伯努利双扭线的 $36\pi$。新结论排除了能量从上方任意逼近双扭线的一列解。上界由二重覆盖圆达到。若第三能级低于这个上界，达到第三能级的所有曲线都只有一次遍历，且[转数为零](../OneTurn/README.zh.md)。$U_3$ 的具体数值仍待确定。

## 为什么有严格能隙

1. [统一中心和尺度](../../SolitonClassification/Third/Normalization.lean)，把已知的双扭线形状换成固定的四次方程。
2. [图像刚性和周期孤立性](../../SolitonClassification/Third/Isolation.lean)保证在第二能级的每个闭合数据附近，所有闭合解都恰有同一能量。这里只需要极限数据闭合，允许极限起点失去原来的规范选择条件。
3. [去掉孤立能级后仍然紧致](../../SolitonClassification/Third/Spectrum.lean)，在大于 $36\pi$ 且不超过 $16\pi^2$ 的实际能量集合上取最小值即可。

[复算步骤](README.md)使用 Lean 4.33.1。539 个模块中新增 6 个，新增模块均无警告。两个已有模块含警告。内核重放核对 10,195 个安全条目，17 个重名证明换名复核，跳过 5 个编译器生成的递归辅助项。项目自定义公理为零。
