# 周期平稳波恰有一个负方向

对[显式平稳波](../StationaryWave/README.zh.md)的周期法向扰动 $v$，令 $p=k'$，$C$ 为恒定应力，$d>0$ 为每周期水平位移。使用第 8 节的雅可比算子

$$
 Jv=v''''+\tfrac52(k^2v')'+(3p^2-k^4/2)v .
$$

[`Jet.cell_index`](../../Migration/Carrier/CellIndex.lean) 证明二次型 $Q(v)=\int_0^{2\pi}vJv$ 存在负方向，任何二维子空间都含有非负方向。检出负方向的线性泛函是 $v'(\pi)-v'(0)$。每个四次连续可微函数都可用 [`Jet.ofC4`](../../Migration/Carrier/NormalJet.lean) 代入。

## 直接配平方

若 $v'(0)=v'(\pi)=c$，则[约束下界](../../Migration/Carrier/AngleConstraint.lean)为

$$
 Q(v)\ge C d c^2.
$$

在两个开半周期上，[恒等式](../../Migration/Carrier/WaveSquare.lean)为

$$
 vJv=\frac{k^2c^2}2+
 \left(v''+k^2v-\frac{p}{k}(v'-c)\right)^2
 +\frac{d}{ds}\left[
 vv'''-v'v''+\frac{k^2}2vv'+3kpv^2-ck^2v+\frac pk(v'-c)^2\right].
$$

两个半周期的端点都是 $k$ 的简单零点。由于同处 $v'-c=0$，用差商的比值可知最后一项[连续延拓为零](../../Migration/Carrier/RemovableFlux.lean)。在各开半周期上，[扣除边界项的原函数](../../Migration/Carrier/JacobiPrimitive.lean)单调。由连续性接到端点，整个周期上的边界贡献相消，得到上述下界。任意两个方向都有一个系数不全为零的线性组合满足该约束。

## 给出负方向

只需取 $v=k$。直接计算

$$
 kJk=\frac{d}{ds}\left(\frac95 k^3p\right)-\frac25 C^2 k^2 .
$$

周期积分给出[精确的瑞利商](../../Migration/Carrier/NegativeMode.lean) $-2C^2/5$，而且 $v'(\pi)-v'(0)=-2C<0$。这给出一个试验方向。该商并不直接给出负特征值，也没有假定 $k$ 是特征函数。

## 接续证明

[平稳波的四个雅可比场](../JacobiModes/README.zh.md)用一阶方程刻画全部零解，并确定周期核与复乘子。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.CellIndexAudit`。本组 8 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 15 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/CellIndexAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier` 中 256 个声明，其中 208 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
