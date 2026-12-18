# 双扭线附近的自相似解

[三页导读源稿](Guide.zh.tex) · [十二页完整证明](HillReturn.tex) · [主定理](../../SolitonClassification/HillReturn/Theorem.lean) · [核验记录](verification.json) · [复算步骤](README.md)

只要求位置靠近的独立结论见[图形孤立性定理](../ImageRigidity/README.zh.md)。

本页研究 [Miura 与 Wheeler 第 1.2 节](https://arxiv.org/html/2404.12619v3#S1.SS2) 的自相似分类问题。设相似中心为原点，膨胀率归一化为 $15/8$。令 $T$ 为单位切向，$N$ 为左法向，$k$ 为有向曲率，$u=\sqrt2 k/3$，$v=u_s$。要求整条曲线在弧长参数下都满足

$$
\max\left\{
|X\cdot N/\sqrt2+u^3|,\,
|X\cdot T/2-uv|,\,
|v^2+u^4/2-1/2|
\right\}<\eta .
$$

对足够小的同一个 $\eta>0$，以下结论成立。既无需指定旋转率，也无需曲线事先有对称性、闭合性或长度上界。

* **时间演化的旋转率为零。** 相邻两个半振荡互为反射。
* **切线的转角决定形状。** 每对弧段上切线转过的角度 $\alpha$ 唯一决定曲线，允许改变弧长起点和整体旋转。每个足够小的实数 $\alpha$ 都能实现。零对应双扭线。
* **分母决定最少走几对弧段。** 当且仅当 $\alpha/(2\pi)$ 为有理数时闭合。既约分母正好等于最小闭合对数，见[平面重建与闭合](../../SolitonClassification/HillReturn/Plane.lean)。
* **有长度上界时双扭线孤立。** 若闭合长度为 $L$ 且 $\eta L<8\pi/(15\sqrt2)$，则只能得到双扭线或其多重覆盖。邻域半径存在，尚无具体数值。

原来的局部返回计算需要大量区间积分。现在只用[二阶方程的比较原理](../../SolitonClassification/HillReturn/Waves.lean)判定一个积分为正。同一积分既排除了旋转，又证明了切线转角可以区分形状。[反射与互易公式](../../SolitonClassification/HillReturn/Return.lean)给出的估计与段数无关。证明只需要原点处的严格可微性。英文稿对其他势函数的推广和解析依赖的附带说明未计入形式化结论。

本目录只处理双扭线附近的分类。Lean 4.33.1 已核验全部十个模块的 1,165 个安全条目。唯一跳过的是编译器生成的递归实现，未引入任何项目公理。
