import SolitonClassification.Ray.LiftedReturn
import SolitonClassification.Limits.VariableClock
import SolitonClassification.Limits.PhaseScale

/-! # A continuous initial phase on the upper branch of the oscillator oval -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

open BernoulliGeometry

def ovalStart (m : ℝ) := arc (arcsin (m*√(2/(1+m^2))))

theorem arc_cont : Continuous arc :=
  continuous_iff_continuousAt.mpr (fun s => (arc_deriv s).continuousAt)

theorem start_cont : Continuous ovalStart := by
  unfold ovalStart
  apply arc_cont.comp
  fun_prop (disch := intro x; positivity)

theorem start_bound (m : ℝ) :
    ovalStart m ∈ Icc (arc (-(π/2))) crest :=
  ⟨arc_strictMono.monotone (neg_pi_div_two_le_arcsin _),
    arc_strictMono.monotone (arcsin_le_pi_div_two _)⟩

theorem upper_branch {m v : ℝ} (o : m^4+v^2 = 1) (v0 : 0 ≤ v) :
    M (ovalStart m) = m ∧ V (ovalStart m) = v := by
  let r := √(2/(1+m^2))
  let t := arcsin (m*r)
  have p : 0 < 1+m^2 := by positivity
  have q : 0 < r := by unfold r; positivity
  have e : r^2 = 2/(1+m^2) := Real.sq_sqrt (by positivity)
  have a : (v/(1+m^2))^2 + (m*r)^2 = 1 := by
    rw [mul_pow,e]
    field_simp
    linarith only [o]
  have b : cos t = v/(1+m^2) := by
    rw [show cos t = _ from Real.cos_arcsin (m*r),show 1-(m*r)^2 = (v/(1+m^2))^2 by linarith,
      Real.sqrt_sq (by positivity)]
  have c : sin t = m*r := by
    have j := sq_nonneg (v/(1+m^2))
    apply Real.sin_arcsin <;> nlinarith
  have d : 1+cos t^2 = r^2 := by
    rw [b,e]
    field_simp
    linarith only [o]
  have w : root t = r := by nlinarith [root_sq t,root_pos t]
  change M (arc t) = m ∧ V (arc t) = v
  constructor
  · rw [M,angle_arc,height,c,w]
    field_simp
  · rw [V,angle_arc,BernoulliGeometry.slope,d,b,e]
    field_simp
    ring

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.start_cont
#print axioms ClosedSimilarity.Limits.Ray.upper_branch
