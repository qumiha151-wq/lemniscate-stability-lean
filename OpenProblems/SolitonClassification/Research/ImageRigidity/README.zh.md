# 只看位置，如何认出双扭线

[三页图解源稿](Guide.zh.tex) · [八页证明](ImageRigidity.tex) · [Lean 主定理](../../SolitonClassification/ImageRigidity/Theorem.lean) · [核验记录](verification.json) · [复算步骤](README.md)

这是 [Miura 与 Wheeler 第 1.2 节](https://arxiv.org/html/2404.12619v3#S1.SS2) 自相似分类问题中的图形孤立性定理。将相似中心放到原点，按尺度归一化使膨胀率为 $15/8$。

存在两个固定正数 $\varepsilon,\delta$，使任意归一化的闭合自相似解满足以下三个等价条件。

1. 整体旋转后，曲线上的每一点，都距离标准双扭线的某个点小于 $\varepsilon$。
2. 整体旋转后，曲线上处处有 $|(x^2+y^2)^2-2(x^2-y^2)|\le\delta$。
3. 改变弧长起点并作整体旋转后，曲线就是双扭线或其多重覆盖。

任一条件都推出旋转率为零。比较点可以独立选取，顺序任意，无需双向靠近，无需曲率、旋转率或长度的先验界。

## 关键步骤

* [一个恒等式控制旋转率](../../SolitonClassification/ImageRigidity/Current.lean)。在半径为 2 的圆盘内，必有一小段弧发生确定的位移，而半径平方的变化量乘以旋转率与膨胀率之比，再取绝对值，结果不超过 1。
* [两个最大值控制曲率](../../SolitonClassification/ImageRigidity/Stress.lean)。适用于任意有界闭合自相似解，常数与长度和覆盖次数无关。
* [极限集上的求导](../../SolitonClassification/ImageRigidity/Limit.lean)只用统一速度上界和紧性。[四次方程恢复内在数据](../../SolitonClassification/ImageRigidity/Contact.lean)的推导也适用于自交点。
* [椭圆最大值](../../SolitonClassification/ImageRigidity/Period.lean)排除过长的最小闭合周期，最后应用[此前的局部分类](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/research/remaining-open-problems/OpenProblems/SolitonClassification/Research/HillReturn/README.zh.md)。

证明中的 $10^{-6}$ 用于得到旋转率的粗上界。最终邻域半径只证明了存在。八页证明中关于其他紧集的推广为补充观察。这个结果没有列出远离双扭线的所有解。

Lean 4.33.1 的 7 个新增模块与 9 个依赖模块已通过独立内核回放，共核查 1,433 个安全条目，跳过编译器生成的一项递归实现。没有项目公理。
