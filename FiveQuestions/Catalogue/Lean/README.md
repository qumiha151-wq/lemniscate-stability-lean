# 从周期轨道到图像极限

[八条 Lean 定理](Disks.lean) · [公理记录](verification.json) · [不变圆盘](../Disks.zh.md) · [形状](../Envelope.zh.md) · [最佳系数](../EnergyWindow.zh.md)

- `forward`、`no_crossing`、`height_step`、`frozen` 验证周期轨道不能穿过只允许单向通过的图，以及由一组这样的图推出的振幅上界。周期为任意自然数。
- `gram` 验证两个平面向量的恒等式，用于建立圆盘坐标。
- `moment_ratio` 验证两组幂级数系数的比值递推。`covariance` 与 `mixtures` 处理任意有限组权重的同序不等式与切线估计。

使用 Lean 4.33.1 和固定 mathlib 缓存直接编译，无警告，公理仅为标准项。解析圆盘的存在性、平均方程、无穷级数与实际曲线的结论仍由书面证明承担。

## 椭圆长轴的方向

[Axis.lean](Axis.lean) 的十个定理对应[同宿轨道的净偏转](../Excursion.zh.md)、[角度闭合](../ArcClosing.zh.md)与[极限路径](../Arcs.zh.md)。

- `net_angle` 将两次求和的主系数代回角度误差。`simple_pole` 和 `exceptional_count` 证明中性响应出现简单极点且目标绕数不为零时，至多排除一个往返数。
- `ends`、`reflect`、`spacing` 核验指定标记分布的端点、反序和间距。`prefix_error` 用最接近的两个标记控制任意前缀的计数误差。`follow` 处理两种偏转符号下的角度误差。
- `part_visit` 控制有限段截断或补齐后的误差。`arclength_fraction` 把各半周长度的一致估计换成整圈相对弧长的估计，没有步数增长损失。

解析轨道、无限尾的收敛、复延拓、长时间拼接、从真解到点集的极限由正文证明。

## 极限点集和变半径拼接

[Star.lean](Star.lean) 的九条定理对应[零轴比图像极限](../Star.zh.md)和[任意长的开链](../Steering.zh.md)。

- `closed_bundle` 在紧集连续投影下证明，投影及每个非空纤维均连通即可推出原集合连通。`ray_fill` 将它用于射线交点的半径，给出整个闭区间。
- `energy_shift` 处理相邻尺度的能量换算，保留二阶余项。`compose_steps` 与 `paired_bound` 把相邻两步合为收缩的一步。
- `chain_bound`、`response`、`solve_chain` 和 `chain_unique` 构造边值递推的解，给出与步数无关的显式上界，以及指定公共参数时的唯一表达式。递推按从链尾到链首编号。

从曲线方程到紧集假设、冻结映射的区间核验、非线性闭合与逼近路径的论证见正文。

## 一处椭圆、拐点计数与直径分布

[LocalEllipse.lean](LocalEllipse.lean) 的九条定理对应[局部定理](../LocalEllipse.zh.md)。它们处理首项平均值的奇偶消去、余项递推的分母、修正商的导数、两条边上的严格余量及首次接触的导数判别。解析展开的统一估计仍见正文。

[DiameterLaw.lean](DiameterLaw.lean) 的七条定理对应[联合分布](../DiameterLaw.zh.md)和[一般能量尺度](../AllMoments.zh.md)。其中 `invert` 证明沿直径的一次积分能恢复两个端点对测试函数的平均，其余定理处理直径的两个积分、方差、矩的最佳常数、全部有限比值及四个零点导出的代数矛盾。紧性、极限的实现与拐点的一致计数仍由论文证明。
