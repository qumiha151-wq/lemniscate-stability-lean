# 反射边、短弧的三阶差和两条无穷尾部

[书面证明](../Crossing.zh.md) · [Lean 源码](ReflectedEdge.lean) · [内核输出摘要](verification.json)

这里核验标准映射第一次到达反射边时的两个关键不等式。使用整数索引，无须用有限长轨道代替负无穷端。

设 $X_i$ 是标准映射的顶点坐标，$Z_i$ 为相应的变分，$\Delta X_i=X_{i+1}-X_i$。输入 HalfOrbit 包括
$$
 \Delta X_i-\Delta X_{i-1}=a\sin X_i,\qquad
 \Delta Z_i-\Delta Z_{i-1}=a\cos X_i\,Z_i .
$$
第一式用到 $i=1$，第二式用到 $i=0$。还要求 $a>0$，$0<X_i<\pi,\ \Delta X_i>0$ 对 $i\le0$ 成立，$X_0+X_1=2\pi$，$X,Z$ 在负无穷趋零，$Z$ 在负无穷尾部为正。这些条件来自[首个交点的构造](../Crossing.zh.md)。

- tail_increase 和 comparison 证明负无穷端的递增判据及 Wronskian 比较。
- sin_chord 和 edge_chord 从正弦的导数与余弦的严格单调性推出两种弦斜率不等式。
- wr_limit 和 half_positive 验证 Wronskian 极限和 $Z_i>0$ 一直到 $i=1$。
- edge_transverse 给出 $(Z_0+Z_1)/2>0$。edge_slope 在 $a=16$ 时给出 $Z_1-Z_0>0$。

## 两次往返的位移

[冻结稿](../FrozenCubic.zh.md) · [两条同宿轨道](../TwoTails.zh.md) · [非零旋转率的闭合](../Rotating.zh.md)

[CubicPassage.lean](CubicPassage.lean) 有八条定理。

* coefficient_test、no_potential 证明三阶 Taylor 系数的消元等价，并以严格的负上界排除势函数表示。数值的区间输入另由 [Python 程序](../frozen_cubic.py)和复尾部推导给出。
* transport_axes 从可逆性与对角单调性得到三条线上准确为零。gauge_change、triangle_nonzero 计算坐标变换后的三次项并检验非零。
* tail_coordinate_change、conormal_step、pair_transfer 核对两个横向导数之差的坐标不变性、线性泛函的一步递推和两次往返所贡献的端点项。

[TailTransport.lean](TailTransport.lean) 有五条定理。对 $x_{i+1}=a_i x_i+b_i$，假设 $|a_i-1|\le Dr^i,\ |b_i|\le Er^i,\ 0\le r<1$。若 $|x_0|+B\le M$，$DM+E\le B(1-r)$，$B\ge0$，则 step_bound、tail_bound、tail_limit 从递推本身证明存在极限 $A$，且 $|x_i-A|\le Br^i$。two_limits 证明起点之差超过 $2B$ 时两极限不同。在两尾稿 (13) 对第一条边之后的部分，可取 $r=1/2$，$D=O(\delta^2)$，$E=O(\delta^3)$，$M=O(\delta^2)$，$B=O(\delta^3)$。最后 no_bounded_variation 对任意指标集证明压缩估计排除非零有界变分，用于旋转稿第 2 节。

## 随转数增长的精确分类

[圆盘参数](../DiskReturns.zh.md) · [共振项](../Resonance.zh.md) · [原始图形](../ThreeFamilies.zh.md)

[ResonanceBound.lean](ResonanceBound.lean) 的八条声明核验 [共振稿 (5)](../Resonance.zh.md) 的正系数比较。coef 是 $e^{(1-h)b}/(1-cb)$ 按 $1-cb$ 乘回去后得到的递推。对 $ph\le1$，用 decay、reserve、scaled_recursion 在 geometric_majorant 证明 $p!$ 乘该项系数至多为一。absorption 和 positive_sum 加入首项误差并按非负权重相加。inflation 与 relative_error 则控制第 $n$ 阶的相对误差。

[DiskLabels.lean](DiskLabels.lean) 的七条声明中，amplitude 控制移去圆心后最小的圆盘半径。relation 核对转角偏差的整数式，integer_window 把严格小于一的整数误差消去。label_from_period 和 labels_converse 证明由原始性推出 $M,N$ 互素、$q=\gcd(M,2)$ 及反向恢复。cubic_scale 计算 $n^2\varepsilon$，separation 由商矩阵的行列式符号区分两种迹范围。

[Quadratic.lean](Quadratic.lean) 的五条声明核验[新共振估计 (2)](../Coefficients.zh.md)和[二次范围](../Quadratic.zh.md)的尺度换算。reflected 反转求和次序。positive_product、action_product 和 mixed_product 由逐项下界、导数递推和有限和的柯西不等式推出卷积估计。最后一条 quadratic_scale 计算 $n\epsilon$。混合项的树展开及反演的应用保留为解析证明。

## 圆端点和同一组整数的图形数

[CircleEdge.lean](CircleEdge.lean) 的六条声明从复圆周上的相对误差界推出圆盘内的非零性、全部相位零点和一次导数非零。这里使用 mathlib 的最大模原理。输入是除去模型振幅和正弦后的全纯误差及其圆周界，出处为[圆端点稿第 3、4 节](../CircleEdge.zh.md)。在正弦零点用导数的比值连续延拓。

[FiveLabels.lean](FiveLabels.lean) 的九条声明包括分数的间距、互素时标记唯一、偏差在零与二之间时的准确整数、最大公因子的恢复、模四选择短支和漂移函数的值域比较。见[零至五张图形](../FiveShapes.zh.md)。

[Shifted.lean](Shifted.lean) 的五条声明检查[复相位线](../Shifted.zh.md)的线性响应、消去共同常数、下界传递及最大模原理。transfer 的输入是两个归一化余量的全纯性、圆周界及指定点处的局部主项下界和交叉项上界。它不要求主项在复圆盘处处非零。

[Multiplicity.lean](Multiplicity.lean) 的七条声明中，all_moduli 对任意实目标值、精度及公倍数，构造同时满足互素、整除和逼近的整数对。其余声明检查[同组整数计数](../Multiplicity.zh.md)的两列分数、角度方程、间距和端点积分比较所用的数值不等式。Riemann 和及分布论证为书面证明。

## 指数长的支撑周期

[PositiveModes.lean](PositiveModes.lean) 的七条声明对应[长周期稿 (3)、(4)、(10)、(11)](../LongHarmonic.zh.md)。从 $H=t e^B$ 的求导递推出发，split_moment 和 adjacent 用强归纳证明 $H_{h+1}\le Kh H_h$，square_shift 给出末阶移位卷积的界。pointwise 和 logarithmic 对任意有限非负权重给出从指数矩估计一阶矩的对数界。phase_projection 和 real_box 核对相位换元与长方体中主分量的上下界。解析输入、加权高次估计、Brouwer 定理的应用及[圆心附近的延拓](../Cartesian.zh.md)由正文证明。

[Offset.lean](Offset.lean) 的九条声明对应[偏移整数的计数](../LongReturns.zh.md)和[整幅图的分布](../ShiftGeometry.zh.md)。前三条给出有符号偏移与原始遍历的等价条件。exact_angle 和 turn_scale 计算角度方程与尺度。small_interval 排除小区间内的非零整数。vanishing_multiple、two_angles 和 ellipses 证明两列角度在频率方框内的共振条件。核逼近、点集误差及能量渐近为书面推导。

## 反射失效的尺度

[Scale.lean](Scale.lean) 的十一条声明对应[定量延拓](../Continuation.zh.md)、[长段传递](../BalancedPassage.zh.md)和[闭合计数](../Scale.zh.md)。disk_chain 核对相邻圆盘上的对数递推。shift_tail 和 neutral_correction 在可求和假设下核验消去横向一次项的无穷级数。neutral_wait 和 neutral_chain 在任意步数下核验两端相遇时的二次误差、接缝变分仅线性累加。response_choice 和 leading_term 检查两种长度至少有一个有效、反向的两项如何相减。其余四条检查同一转数的互素条件、二的幂长反号字串的原始性及总长度。三圆定理的应用、解析坐标、真实闭合方程的解与图形的重建由正文处理。

## 构建与范围

在本目录按工具链和 mathlib 固定版本执行

~~~sh
lake build
~~~

记录来自直接调用 Lean 4.33.1 编译器及已有依赖缓存，95 条声明均检查公理，无警告。实际流到标准映射的极限、同宿交点的解析延拓、冻结问题与真实轨道的匹配、误差界的解析推导、圆盘解析平均、周期方程的求解、整圈拼接和几何计数保留为书面证明。这里的 Lean 结论只覆盖上面列明的部分。
