import LengthGrowth.Inflections.FourMoments

/-! # Physical bending energy and the exact constant beyond the growing arc length -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Inflections
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront

open LengthGrowth.RotatingFront.Rows
open LengthGrowth.RotatingFront.Rows.Join
open LengthGrowth.Winding

variable {a : Profile} {C R B η : ℝ} {l : ℝ → ℝ}
variable {W : LoopData} {Q : ℝ → ℝ → ℝ}

variable {Z : ℝ → ℝ → ℝ}

def bending (k v : ℝ → ℝ) := (∫ u in (0:ℝ)..4, (k u)^2 * v u)/2

variable (e : Evolution a C R B η l W Q) (h : Labels Z)
include e h

theorem energy_identity {t : ℝ} (d : 0 ≤ t) :
    loopScale t * bending (relabel (physK W) Z t) (relSpeed (physSpeed l) Z t) =
      2 * l (loopClock t) * (∫ u in (0:ℝ)..1, (W (loopClock t) 0 u)^2) := by
  let τ := loopClock t
  let f := loopK W τ
  have i : 0 < τ := loopClock_pos d
  have p := loopScale_pos t
  have c : Continuous f := (e.flow.loopK_smooth i).continuous
  have v : Function.Periodic (fun u => (f u)^2) 4 := fun u => by
    change (arcReflect (W τ 0) (u+4))^2 = _
    rw [arcReflect_periodic]
    rfl
  have s := substitute v (c.pow 2) (labels_change h d)
  have w (u) : (relabel (physK W) Z t u)^2 * relSpeed (physSpeed l) Z t u =
      (l τ/loopScale t)*((f (Z t u))^2*deriv (Z t) u) := by
    change ((loopScale t)⁻¹ * f (Z t u))^2 * (loopScale t*l τ*deriv (Z t) u) = _
    field_simp
  unfold bending
  simp_rw [w]
  have a' : (∫ x in (0:ℝ)..4, (f x)^2) = 4 * ∫ x in (0:ℝ)..1, (W τ 0 x)^2 :=
    four_integral (e.flow.mode_ends i.le).1 c
  rw [intervalIntegral.integral_const_mul,s,a']
  change _ = 2*l τ * (∫ u in (0:ℝ)..1, (W τ 0 u)^2)
  field_simp
  ring

theorem energy_constant :
    Tendsto (fun t => loopScale t * bending (relabel (physK W) Z t)
      (relSpeed (physSpeed l) Z t) - 2*l (loopClock t)) atTop (𝓝 (2*bendOffset a)) := by
  apply (((quarter_offset e).comp loopClock_top).const_mul 2).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t d
  rw [energy_identity e h d]
  simp only [Function.comp_apply]
  ring

end LengthGrowth.Inflections

#print axioms LengthGrowth.Inflections.energy_identity
#print axioms LengthGrowth.Inflections.energy_constant
