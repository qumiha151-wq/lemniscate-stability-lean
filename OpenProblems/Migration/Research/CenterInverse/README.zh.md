# 中心微观方程的共同近似右逆

[`Center.center_inverse` 和 `Center.center_eventually`](../../Migration/Carrier/Center/CenterInverse.lean) 给出选取参数的顺序。固定光滑正速率 $c$ 和阶数 $j,K$，其中 $K\ge j+4$。先选取常数 $L,Q,H$，再任取 $0<\eta\le 1/2$。对所有充分大的整数 $N$，可选整数 $R$ 满足 [`Scales`](../../Migration/Carrier/Center/CentralScales.lean) 的条件。三个常数都与 $N,R,\eta$ 无关。

## 两种时间范数下的同一个解

令 $Q_0$ 为逐行去掉平移分量的投影，$D$ 为慢频率上的倒数权重，$\mathcal F$ 表示限制到长周期曲线。对加权后的双重傅里叶系数 $x$，[`Pair`](../../Migration/Carrier/Center/CenterPair.lean) 给出线性输出 $Y,Z$，满足 $Y_\tau=Z$ 的积分形式。时间范数可取 $L^1$ 或连续函数的一致范数。两种构造在连续输入上相容，且

$$
\begin{aligned}
 |Z|_{j,p}+|Y|_{j+4,p}&\le L\|x\|_{0,j;p},\\
 |Z+c\mathcal J_{\rm phys}Y-\mathcal F D Q_0 x|_{j,p}
 &\le \eta Q\|x\|_{0,j;p},\\
 |Y|_{j,\infty}&\le H\|x\|_{0,j;1}.
\end{aligned}
$$

前两行对两种时间范数都成立。最后一行用可积输入控制解的逐时刻大小。

## 哪些输入不受投影影响

[`BalancedRows.fixed`](../../Migration/Carrier/Center/TranslationFree.lean) 允许系数取值于复巴拿赫空间。若每个慢频率上的一行系数分别与法向量的两个坐标函数正交，则 $Q_0 x=x$。[`response_full`](../../Migration/Carrier/Center/CenterEstimate.lean) 因而直接控制原输入的残差。

[误差的两项来源](../CentralResidual/README.zh.md)只涉及微观方程。一般输入余下的两个平移分量还需要宏观方程。

## 接续证明

[用带权能量证明伴随方程的唯一性](../AdjointUniqueness/README.zh.md)处理两个平移分量对应的宏观方程所需的唯一性。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Center.CenterInverseAudit`。本组 8 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 284 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Center/CenterInverseAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Center` 中 151 个声明，其中 115 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
