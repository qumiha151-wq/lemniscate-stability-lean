import BernoulliFlow.Labels

/-! # Partial lengths and their exact material velocities -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace BernoulliFlow


namespace Evolution

open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open ClosedSimilarity ClosedSimilarity.Turning OneTurnFlow
open Contraction Entry

open Smoothing (slice slice_eq)
variable (c : ForwardImmersion) {t : ℝ}

def speedX (t : ℝ) := speed (X c t)
def stretch (t : ℝ) := materialLengthRate (X c t) c.period/tau
def sweep (t x : ℝ) := materialLengthRate (X c t) (point c t x)

theorem speed_posX (t u : ℝ) : 0<speedX c t u := speed_pos (slice c t).regular u

theorem speedX_c : Continuous (Function.uncurry (speedX c)) := clipped c c.speed_continuousOn

theorem rate_c :
    Continuous (fun p : ℝ × ℝ => materialLengthRate (X c p.1) p.2) := by
  have f := clipped c c.force_continuousOn
  have k := clipped c c.curvature_continuousOn
  exact intervalIntegral.continuous_parametric_primitive_of_continuous
    (a₀:=0) (μ:=volume) (f:=fun t u => curvature (X c t) u*ActualFlow.force (X c t) u*speedX c t u)
    ((k.mul f).mul (speedX_c c))

@[fun_prop] theorem stretch_c : Continuous (stretch c) := by
  have h := (rate_c c).comp (continuous_id'.prodMk (continuous_const (y:=c.period)))
  simp only [Function.comp_def] at h
  exact h.div_const tau

theorem sweep_c : Continuous (Function.uncurry (sweep c)) := by
  have h := (rate_c c).comp (continuous_fst.prodMk (point_c c))
  simp only [Function.comp_def,Function.uncurry] at h
  exact h

theorem length_d (hf : c.IsNormalFEF) (ht : 0<t) (u : ℝ) :
    HasDerivAt (fun s => materialLength (c.position s) u)
      (materialLengthRate (c.position t) u) t := by
  have i := hasDerivAt_intervalIntegral_of_jointC1 (a:=0) (b:=u)
    (F:=fun s => speed (c.position s)) isOpen_Ioi
    (c.interior.speed_joint_smooth.of_le (by simp)) (mem_Ioi.mpr ht)
  apply i.congr_deriv
  apply intervalIntegral.integral_congr
  intro v _
  have d := c.interior.speed_time_hasDerivAt (mem_Ioi.mpr ht) v
  rw [(c.interior.arcTurn_frameRate (c.interior_isNormalFEF hf) (mem_Ioi.mpr ht) v).2] at d
  exact d.deriv.trans (mul_comm _ _)

theorem lengthX_d (hf : c.IsNormalFEF) (ht : 0<t) (u : ℝ) :
    HasDerivAt (fun s => materialLength (X c s) u)
      (materialLengthRate (X c t) u) t := by
  rw [X_eq c ht.le]
  apply (length_d c hf ht u).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with s hs
  rw [X_eq c hs.le]

theorem rad_d (hf : c.IsNormalFEF) (ht : 0<t) :
    HasDerivAt (rad c) (stretch c t) t :=
  (lengthX_d c hf ht c.period).div_const tau
end Evolution

end BernoulliFlow

#print axioms BernoulliFlow.Evolution.lengthX_d
#print axioms BernoulliFlow.Evolution.rad_d
#print axioms BernoulliFlow.Evolution.sweep_c
