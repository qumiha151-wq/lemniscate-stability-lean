# 用两个半轴描述整线上的四阶算子

[`whole_sectors_iff` 与 `diagonal`](../../LengthGrowth/TwoEnds/SectorCoordinates.lean) 给出[一般转数构造第 2 节](../RotatingFront/AllTurning.md)中整线算子的分解。任意整线输入都可以使用这套坐标，输入无需预先满足某种奇偶性。

## 定义域

把 $x$ 和 $y$ 分别看成右边的函数和左边反射后的函数。两个自变量都从原点向外增大。[拼接条件](../../LengthGrowth/TwoEnds/Transmission.lean)是

$$
x^{(j)}(0)=(-1)^j y^{(j)}(0),\qquad j=0,1,2,3.
$$

[`WholeH4`](../../LengthGrowth/TwoEnds/WholeSobolev.lean) 要求零至四阶的各项都平方可积，且前四项有连续代表，任意两点的差等于后一项的有向积分。这是一维 Sobolev 空间的绝对连续代表表述。

[`whole_iff`](../../LengthGrowth/TwoEnds/NecessaryTraces.lean) 双向证明了这个条件恰好等价于两边各自导数相容并满足上面的四个等式。证明直接计算[跨过原点的积分](../../LengthGrowth/TwoEnds/LinePieces.lean)，反向从积分恢复两侧的连续代表。令 $e=(x+y)/2$、$o=(x-y)/2$，则 $e$ 的一、三阶迹为零，$o$ 的零、二阶迹为零，且 $x=e+o,\ y=e-o$。

## 算子

1. [反射恒等式](../../LengthGrowth/TwoEnds/OutwardEquation.lean)从非线性方程出发。令 $Rk(s)=-k(-s)$，先证明 $\mathcal B(Rk)(s)=-\mathcal B(k)(-s)$，再在奇剖面处对参数求导。于是左右两边采用向外坐标后，线性化使用同一公式。
2. [低阶项](../../LengthGrowth/TwoEnds/ArmModel.lean)只读取 $v,v',v''$，保留中心取值。其在两个分量上的限制恰好给出[已验证的算子](../CenteredVariation/README.zh.md)。
3. [整线与两半轴的有界线性双射](../../LengthGrowth/TwoEnds/LineCoordinates.lean)用于合并输出。[`ArmModel.line_variation`](../../LengthGrowth/TwoEnds/WholeOperator.lean)证明，对任意 $C^4$ 且各阶至四阶平方可积的输入，整线算子几乎处处等于原方程的方向导数。

这一组结果确定了空间算子和定义域。[整线加权右逆](../CentralEvolution/README.zh.md)给出了时间演化与统一估计。

## 复核

在 [LengthGrowth](../../) 运行 `lake build LengthGrowth.TwoEnds.WholeLineDomainAudit`。本组 13 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 343 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/TwoEnds/WholeLineDomainAudit.lean)覆盖本次导入的 `LengthGrowth.TwoEnds` 中 336 个声明，其中 258 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
