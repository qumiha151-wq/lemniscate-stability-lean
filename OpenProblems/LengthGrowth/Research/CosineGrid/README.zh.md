# 统一坐标下的余弦权重

[`System.Evolution.moments`](../../LengthGrowth/TwoEnds/GridMoments.lean) 给出两臂合成的余弦读数对时间的弱导数，频率 $\xi$ 暂时可以是任意实数。核心是使用同一个归一化坐标 $Z$。

## 固定两端，保留中心移动

设 $u\in[0,1]$ 从中心朝外增大，$\varepsilon$ 在左右两臂分别为 $-1,+1$。设左臂实际长度为 $m$，两臂实际总长为 $d$。则

$$
 X=L u+b(1-\chi(u)),\qquad Z=(m+\varepsilon X)/d.
$$

[截断在缩放下的恒等式](../../LengthGrowth/TwoEnds/RescaledChart.lean)和[实际长度的方程](../../LengthGrowth/TwoEnds/WholeFrame.lean)确定 $X,Z$ 的位置、速度和雅可比。[端点和中心](../../LengthGrowth/TwoEnds/GridEnds.lean)满足

* 左右外端分别对应 $0,1$，两端 $Z_t=0$。
* 中心在两侧的坐标均为 $m/d\in(0,1)$，$Z_t$ 也相同。

## 权重的时间导数

取 $A=Z_u\cos(\xi Z)$，$T=Z_t\cos(\xi Z)$。由[单臂参数](../../LengthGrowth/TwoEnds/MovingGrid.lean)和[混合导数公式](../../LengthGrowth/TwoEnds/GridSpeed.lean)，

$$
                    A_t = T_u .
$$

[权重正则性](../../LengthGrowth/TwoEnds/GridWeight.lean)保证可以直接使用[移动加权积分](../ArmMoments/README.zh.md)。对两臂向外读取的曲率 $h_\varepsilon$，于是有

$$
 \frac{d}{dt}\sum_\varepsilon\int_0^1 A h_\varepsilon\,du
  =\sum_\varepsilon\int_0^1(T_u h_\varepsilon + A\partial_t h_\varepsilon)\,du .
$$

左臂的 $Z_u$ 为负，正好给向外读取的曲率补上方向符号。

## 接续证明

[余弦读数的演化方程](../CosineEvolution/README.zh.md)消去高阶空间导数和中心边界项。

## 复核

在 [LengthGrowth](../../) 运行 `lake build LengthGrowth.TwoEnds.CosineGridAudit`。本组 8 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1092 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/TwoEnds/CosineGridAudit.lean)覆盖本次导入的 `LengthGrowth.TwoEnds` 中 3352 个声明，其中 2314 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
