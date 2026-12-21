import Migration.Carrier.ForceDerivative

/-! # A regular normal graph defines the full geometric cell and its force -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Jet
variable (V : Jet) {s t r : ℝ}

theorem force_cont (h : ∀ s, 0 < V.along t s) : Continuous (V.force t) := by
  have a : Continuous (V.along t) := section_cont fun _ => V.along_cont.continuousAt
  have b : Continuous (V.across t) := continuous_const.mul V.cu
  have x : Continuous V.aa := (k_cont.mul V.cv).neg
  have y : Continuous V.ax := ((p_cont.mul V.cv).add (k_cont.mul V.cu)).neg
  have z : Continuous V.axx := ((k_cont.pow 3).div_const 2 |>.mul V.cv).sub
    ((continuous_const.mul p_cont).mul V.cu) |>.sub (k_cont.mul V.cw)
  have w : Continuous V.axxx :=
    (((((continuous_const.mul (k_cont.pow 2)).mul p_cont).mul V.cv).add
      ((continuous_const.mul (k_cont.pow 3)).mul V.cu)).sub
      ((continuous_const.mul p_cont).mul V.cw)).sub (k_cont.mul V.cz)
  have f : Continuous V.det2xx := (((y.mul V.cz).add (x.mul V.cr)).sub (V.cw.mul z)).sub
    (V.cu.mul w)
  have q : Continuous (V.metric t) := (a.pow 2).add (b.pow 2)
  have l : Continuous (V.mx t) := continuous_const.mul ((a.mul y).add (b.mul V.cw))
  have o : Continuous (V.mxx t) := continuous_const.mul (((a.mul z).add (b.mul V.cz)).add
    (continuous_const.mul ((y.pow 2).add (V.cw.pow 2))))
  have g : Continuous (V.det t) := continuous_iff_continuousAt.mpr fun s => (V.det_d t s).continuousAt
  have m : Continuous (V.detX t) := continuous_iff_continuousAt.mpr fun s => (V.detX_d t s).continuousAt
  have n : Continuous (V.detXX t) := ((((((k_cont.pow 3).neg.div_const 2).mul q).add
    ((continuous_const.mul p_cont).mul l)).add (k_cont.mul o)).add
      (continuous_const.mul V.cr)).add (continuous_const.mul f)
  have j : Continuous (V.Rx t) := ((n.mul q).sub ((continuous_const.mul m).mul l)).sub
    ((continuous_const.mul g).mul o)
  have r : Continuous (V.R t) := continuous_iff_continuousAt.mpr fun s => (V.R_d t s).continuousAt
  have i : Continuous (V.numerator t) := ((j.mul q).sub ((continuous_const.mul r).mul l)).add
    ((g.pow 3).div_const 2)
  exact i.div (q.sqrt.pow 9) fun s => pow_ne_zero _ (V.speed_pos (h s)).ne'

theorem speed_period (q : Function.Periodic V.v (2*π)) (t : ℝ) :
    Function.Periodic (V.speed t) (2*π) := by
  intro s
  simp only [speed,along,across,k_period s,q s,periodic_d V.dv q s]

def slice (q : Function.Periodic V.v (2*π)) (h : ∀ s, 0 < V.along t s) : Slice where
  σ := V.speed t
  θ := V.angle t
  k := V.K t
  p := V.P t
  force := V.force t
  reg s := V.speed_pos (h s)
  cs := section_cont fun _ => V.coefficients.1.continuousAt
  cf := V.force_cont h
  ps := V.speed_period q t
  pt := V.angle_period q t
  dt s := V.turn (h s)
  dk s := V.K_d (h s)
  dp s := V.P_d (h s)

end Jet

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Jet.force_cont
