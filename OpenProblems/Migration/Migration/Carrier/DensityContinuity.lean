import Migration.Carrier.DensityVariation

/-! # Joint continuity sufficient for differentiating the cell energy twice -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Jet
variable (V : Jet) {s t r : ℝ}

theorem coefficients : Continuous (Function.uncurry V.speed) ∧
    Continuous (Function.uncurry V.det) ∧ Continuous (Function.uncurry V.metric1) ∧
    Continuous V.metric2 ∧ Continuous (Function.uncurry V.det1) ∧ Continuous V.detD := by
  have x : Continuous V.aa := (k_cont.mul V.cv).neg
  have y : Continuous V.ax := ((p_cont.mul V.cv).add (k_cont.mul V.cu)).neg
  have z : Continuous V.det2 := (x.mul V.cw).sub (V.cu.mul y)
  have a := V.along_cont
  have b : Continuous (Function.uncurry V.across) := continuous_fst.mul (V.cu.comp continuous_snd)
  have q : Continuous (Function.uncurry V.metric) := (a.pow 2).add (b.pow 2)
  have r : Continuous (Function.uncurry V.metric1) := continuous_const.mul
    ((a.mul (x.comp continuous_snd)).add (b.mul (V.cu.comp continuous_snd)))
  have u : Continuous V.metric2 := continuous_const.mul ((x.pow 2).add (V.cu.pow 2))
  exact ⟨q.sqrt,(((k_cont.comp continuous_snd).mul q).add
    (continuous_fst.mul (V.cw.comp continuous_snd))).add
      ((continuous_fst.pow 2).mul (z.comp continuous_snd)),r,u,
    (((k_cont.comp continuous_snd).mul r).add (V.cw.comp continuous_snd)).add
      ((continuous_const.mul continuous_fst).mul (z.comp continuous_snd)),
    (k_cont.mul u).add (continuous_const.mul z)⟩

theorem density_cont (a : 0 < V.along t s) :
    ContinuousAt (Function.uncurry V.density) (t,s) ∧
    ContinuousAt (Function.uncurry V.density1) (t,s) ∧
    ContinuousAt (Function.uncurry V.density2) (t,s) := by
  obtain ⟨h,u,v,j,l,m⟩ := V.coefficients
  have p : Function.uncurry V.speed (t,s) ≠ 0 := (V.speed_pos a).ne'
  have b := h.continuousAt (x := (t,s))
  have c : ContinuousAt (Function.uncurry V.speed1) (t,s) :=
    v.continuousAt.div (continuousAt_const.mul b) (mul_ne_zero two_ne_zero p)
  have d : ContinuousAt (Function.uncurry V.speed2) (t,s) :=
    (((j.comp continuous_snd).continuousAt.div_const 2).sub (c.pow 2)).div b p
  have e : ContinuousAt (Function.uncurry V.factor) (t,s) :=
    continuousAt_const.div (b.pow 5) (pow_ne_zero _ p)
  have f : ContinuousAt (Function.uncurry V.factor1) (t,s) :=
    (continuousAt_const.mul c).div (b.pow 6) (pow_ne_zero _ p)
  have g : ContinuousAt (Function.uncurry V.factor2) (t,s) :=
    ((continuousAt_const.mul (c.pow 2)).div (b.pow 7) (pow_ne_zero _ p)).sub
      ((continuousAt_const.mul d).div (b.pow 6) (pow_ne_zero _ p))
  have k := u.continuousAt (x := (t,s))
  have i := l.continuousAt (x := (t,s))
  have n := (k.pow 2).div_const 2
  exact ⟨n.mul e,((k.mul i).mul e).add (n.mul f),
    ((((i.pow 2).add (k.mul (m.comp continuous_snd).continuousAt)).mul e).add
      (((continuousAt_const.mul k).mul i).mul f)).add (n.mul g)⟩

end Jet

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Jet.density_cont
