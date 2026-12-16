# 质心能逃向无穷远，一份只用三个初值的证明

[总定理](../../CentroidEscape/ShortSolution.lean) · [精确闭合条件](../../CentroidEscape/ShortMatch.lean) · [通用不动点定理](../../CentroidEscape/ShortRoot.lean) · [英文证明](CentroidChord.tex) · [公理审计](../../CentroidEscape/ShortAudit.lean) · [复核记录](verification.json)

把一根均匀的细线沿闭曲线铺好，按线长求它的平均位置，就得到这里说的质心。对 [Miura 和 Wheeler 第 1.2 节](https://arxiv.org/abs/2404.12619v3) 的质心问题，答案是**能**。存在一条光滑的闭浸入平面曲线，在自由弹性流下满足

$$
\overline x(t)=c(1+4t)^{1/4},\qquad
0.5048248661035<c<0.5048248661036 .
$$

这里 $t\ge0$，流的速度完全沿法向，曲线允许自交。横坐标趋向正无穷已经足以证明质心逃逸。曲线能否整体越过一条直线是[另一个问题](../../../Migration/Native/README.zh.md)。

## 缩短证明的关键

寻找一个不断等比放大的形状。沿弧长走半圈，从横轴上出发，初始切线向上。调节出发位置 $a$、初始曲率 $b$ 和半圈的长度 $L$。要求终点回到横轴，切线垂直，曲率导数为零。这三项误差组成 $F(a,b,L)$。只要能精确找到一个零点，按对称性接上另一半就得到光滑的闭浸入。

难点是从接近闭合推出真的闭合。取一个固定有理矩阵 $B$，令 $f(p)=p-BF(p)$。用下面的通用估计证明 $f$ 把两点间的距离缩短到原来的十分之一以内。

假设连续映射在以 $p$ 为中心、半径 $2d$ 的盒子上满足

$$
\left\| f\left(\frac{x+y}2\right)-\frac{f(x)+f(y)}2\right\|\le M\|x-y\|_\infty^2 .
$$

每个坐标方向只测一次，若 $\|f(p+d e_i)-f(p)\|\le A d$，它在半径 $d/2$ 的盒子上就满足

$$
\|f(y)-f(x)\|\le n(A+20Md)\,\|y-x\|_\infty .
$$

证明分三步。

1. [控制一条弦](../../CentroidEscape/ShortChord.lean)。在长度为 $d$ 的线段上，函数与端点线性插值的差不超过 $4Mt(d-t)$。从误差范数里扣掉这个二次式，在最大值点把离它较近的端点反射到另一边。中点估计立即给出最大值不大于零。
2. [把弦平移](../../CentroidEscape/ShortTransport.lean)。平行四边形的两条对角线共用中点。把两次中点估计相减，即可控制平移前后的增量差。再用第 1 步把线段缩短。
3. [拼成任意两点](../../CentroidEscape/ShortCube.lean)。在较小的盒子里，每次只改一个坐标，最多走 $n$ 段。上述证明对任意有限维数成立，值域可以取实赋范空间。

这里 $n=3$，取 $d=10^{-17}$、$A=1/50$、$M=6\times10^{13}$，得到上界 **0.096**。取半径 $10^{-20}$ 就能保证映射把小盒子送回自身。于是闭合方程在这个小盒子内有精确解，在半径 $d/2$ 内唯一。此处只证明局部唯一。

## 哪些地方还需要计算

对于初始位置和曲率两个方向，各多走一条参考轨道。第三个方向是长度，直接用终点速度和时间余项估计。总共三条轨道。用[两个配方](../../CentroidEscape/MetricDisk.lean)得到适用于两个圆盘的微分不等式，再用[中点估计](../../CentroidEscape/ShortCombined.lean)处理端点随长度变化的效应。整个闭合论证不需要对解关于初始参数求导。多项式微分方程本身的导数以及沿轨道的时间导数仍在证明中使用。

[中心](../../CentroidEscape/ShortCenter.lean)、[位置扰动](../../CentroidEscape/ShortPosition.lean)、[曲率扰动](../../CentroidEscape/ShortCurvature.lean)各有 24 段 52 次多项式。每段检查两个端点、整段范围和常微分方程的残差。残差的上界为 $10^{-35}$。用一个大整数表示整列系数时，[逐位还原定理](../../CentroidEscape/ShortRecover.lean)排除了进位造成的误判。Lean 在内核里完成 72 段检查。三条路径上的误差控制和闭合推论都是定理。生成多项式时采用的浮点或十进制近似不进入证明假设。

旧的[完整验证](../../FullVerification.txt)核验了五条各 750 段的路径。这里的证明可以独立于旧数据编译，并给出上述具体的质心系数范围。另有一份[无需数值积分的渐近论证](../Analytic/RadialCentroid.md)，有关曲线族的构造仍有只写在文稿中的步骤。

## 复核

使用仓库锁定的 Lean 4.33.1 和 Mathlib。在本项目目录 `OpenProblems/CentroidEscape` 执行

```sh
lake build CentroidEscape.ShortAudit
```

主定理名为 `CentroidEscape.Short.smooth_FEF_centroid_escape`。短证的 720 个声明通过了公理检查，仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。三份表格使用 `decide +kernel`。这条证明路径没有使用 `native_decide`。

可选的 `python Research/Chords/regenerate.py` 用 Python 标准库重新生成候选多项式并逐份比较，默认不改动源文件。加 `--out` 后接一个目录，可以把生成结果写到该处。上述 Lean 命令直接使用仓库中的三份表格，无需运行 Python。
