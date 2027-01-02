# 圆端连接的 Lean 核验

[论证索引](../README.zh.md) · [编译及公理记录](verification.json)

十三个模块，共 119 个定理。用 Lean 4.33.1 和项目固定的 mathlib 版本，直接调用编译器和已有依赖缓存。各模块无警告，每一个定理都列出公理依赖。记录中只有标准公理。可在本目录用 Lake 和相同版本的依赖重新构建。

- [SwitchMatch](SwitchMatch.lean) 的十三条定理核验[异向圆端匹配](../Switches.zh.md)中的分隔条件、同斜率配对、矩形四角及联合单射性、两种逆向匹配排除后的八次换向下界和四个变号点时的增长系数比较。读数及偏导的区间界由[独立程序](../SwitchCheck.zh.md)给出。分段积分另见[长度模块](../../Length/Lean/TwoPassages.lean)。
- [RotationBound](RotationBound.lean) 的十三条定理核验[任意旋转率的一次反向分类](../Rotation.zh.md)的速度估计、原函数和深度代价、修正密度、通量判据、图像分离与两读数的单射性。还证明在任意有限个误差列上，中途分割不会丢掉原状态。导数符号和驻点区间由[区间核验](../RotationCheck.zh.md)给出。
- [ShotMatch](ShotMatch.lean) 从两端驻点的区间界与严格单调性出发，证明两端相位相同、轴上读数为零、任意匹配必在两张已知图形中。对应[射击分类](../Exhaustion.zh.md)。区间输入由单独的数值证书给出。
- [ReturnDip](ReturnDip.lean) 从四个真实支撑方程及正负无穷端的圆极限出发，证明曲率不恒为一时必有 $k<-3/4$。这里在整轴上证明原函数单调性会迫使原函数恒定，无须事先给出尾部的积分界。另有虚轴上的特征多项式下界。对应[极限稿](../Compact.zh.md)。
- [PulseShift](PulseShift.lean) 对任意指标集和置换，证明 $v_i-\chi v_{p(i)}=g_i$ 在 $|\chi|\ne1$ 时存在唯一有界解，给出 $1/\left|1-|\chi|\right|$ 的一致逆界。包含有限循环和无限双向序列，另验证三行线性化的消元。对应[分组构造](../Codes.zh.md)。
- [CircularGap](CircularGap.lean) 核对能量差的恒等式和误差、坏段吸收、半径大时的截断窗口不等式，以及在任意保持测度的两个移位下抵消二阶差分。对应[统一估计](../Excess.zh.md)。
- [GapPhase](GapPhase.lean) 证明双间距相位导数公式中的比值严格为正，核对分子、模平方和两种次序的行列式等代数步骤。对应[两段开弧](../Two.zh.md)。
- [OrderRank](OrderRank.lean) 核验正加权和不消失、循环中消去第二组指数变量并唯一确定公共旋转参数的步骤，以及超越次数不等式给出的整数限制。对应[任意排列](../AllOrders.zh.md)。
- [CubicTransfer](CubicTransfer.lean) 的十条定理包括连续时间上复乘积守恒、非共振分母和收缩常数、可逆传递的三个恒等平面、三次齐次项、循环求和与三段开链的旋转判别。对应[圆端坐标](../Normal.zh.md)和[准确传递](../Transfer.zh.md)。
- [GapCuts](GapCuts.lean) 的十一条定理包括任意有限链的消元和零核、异类弧对的严格斜率比较、不等模的循环仿射方程、四段排序区域的变换与计数系数。对应[间距判据](../Spacing.zh.md)和[三、四次离圆](../Four.zh.md)。
- [DetunedRank](DetunedRank.lean) 的八条定理核验[二频率证明](../Detuning.zh.md)的特征根消元、有限集合中新的输入位置、三项不能由两项抵消，以及对任意域扩张，从两个根被交换和乘积固定推出矛盾。
- [FiveReturn](FiveReturn.lean) 的十条定理核验交替开链的消元、三阶旋转项、三个异类边的相位排除所用不等式、权比与五个间距的排序条件和系数。对应[开链](../Residues.zh.md)及[五次离圆](../Five.zh.md)。
- [MomentCounts](MomentCounts.lean) 的十六条定理核验[各次矩比较](../Moments.zh.md)中的局部微分排除、能量差与零点数换算、异向连接计数，以及[分段编码](../Resolution.zh.md)中的误差吸收和弧长同步。特别地，`half_unit` 在开集上利用微分方程排除半单位曲率附近的力和曲率恒等。

区间程序的数值断言独立运行。指数尾参数化、非线性连接、Ax 定理及其应用中复解析解弧的代数排除、实解析有限性、最终计数和紧性仍由书面证明给出。编译记录不代表这些分析结论已经全部在 Lean 中证明。
