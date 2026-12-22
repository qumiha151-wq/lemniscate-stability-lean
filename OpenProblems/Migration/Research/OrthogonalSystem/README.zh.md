# 变化主方向下的自由端右逆

[`orthogonal_inverse`](../../Migration/Carrier/MovingFrame/OrthogonalSystem.lean) 是第 9 节光滑系数情形的结论。设 $a<b$，空间周期 $2\pi$，$A,B,C$ 光滑，
$A=R\operatorname{diag}(c,-c)R^t$，$R$ 是光滑周期正交矩阵，且 $c$ 在闭时间区间上有正下界。方程

$$
u_t-Au_{xx}-Bu_x-Cu=f
$$

有同一个有界线性右逆满足

$$
\|u_t\|_{0,p}+\|u\|_{2,p}\le K\|f\|_{0,p}\quad(p=1,\infty),
\qquad
\|u\|_{0,\infty}\le K\|f\|_{0,1}.
$$

空间指标表示傅里叶系数带权绝对和，时间指标 $1$ 用 $L^1$ 等价类，$\infty$ 用连续路径。解不指定起点和终点。Lean 用复系数表示两分量的复化。光滑周期系数在全时空定义，正下界和主方向恒等式只在所用时间区间要求。这里没有验证仅有固定有限阶导数的情形。

## 为何两种输入得到同一个解

* [`Frame.Diagonalizes.free_estimates`](../../Migration/Carrier/MovingFrame/FrameEstimates.lean) 允许任意光滑周期基底，只需 $RS=I$ 和 $AR=R\operatorname{diag}(c,-c)$。也可以[逐列检查](../../Migration/Carrier/MovingFrame/EigenvectorTest.lean)特征向量。
* 在对角主部右逆前乘输入变换 $S$，输出乘 $R$。[`trace_match` 和 `weight_match`](../../Migration/Carrier/MovingFrame/TraceChange.lean) 同时验证零阶连续轨迹和二阶加权输出的一致性。
* [`dense_inc`](../../Migration/Carrier/MovingFrame/DenseInclusion.lean) 先在单个系数上逼近，再用绝对可和性恢复整个序列。[`dense_integral`](../../Migration/Carrier/MovingFrame/DenseTrace.lean) 把积分方程传到极限，避免对 $L^1$ 等价类作点值求导。
* [`Solver.classical`、`continuous_equation`、`integral_equation` 和 `common`](../../Migration/Carrier/MovingFrame/FrameEquations.lean) 分别给出原坐标逐点方程、两种时间范数下的傅里叶方程以及相容性。

这一步解决固定宏观区间上的线性问题。长周期曲线还需要换算时间尺度，将平移方向与其余频率重新组合，并控制非线性误差。

## 接续证明

[相位方程的两个主方向与共同右逆](../PhaseInverse/README.zh.md)直接使用切向量及其垂线作为主方向，证明相位线性化的右逆估计。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.MovingFrame.OrthogonalSystemAudit`。本组 10 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 415 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/MovingFrame/OrthogonalSystemAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.MovingFrame` 中 264 个声明，其中 174 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
