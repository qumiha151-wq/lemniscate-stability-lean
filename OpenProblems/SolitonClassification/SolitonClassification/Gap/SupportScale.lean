import SolitonClassification.Gap.PhysicalZero

/-! # Stress extrema and total turn commute with dilation of the support. -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
open Branch
namespace Selected
open SlowStress
namespace Gap

open Exponential Radius

theorem least_value (p : Circuit) : IsLeast (range (size p.z)) (p.H*p.minimumStress) := by
  obtain ⟨s,_,e,d⟩ := p.least_stress
  constructor
  · refine ⟨p.A*s,?_⟩
    rw [←e,p.scaled_size,mul_div_cancel₀ _ p.Hp.ne']
  · rintro _ ⟨t,rfl⟩
    have i := d (t/p.A)
    rwa [p.scaled_size,mul_div_cancel₀ _ p.Ap.ne',le_div_iff₀ p.Hp,mul_comm p.minimumStress] at i

theorem support_turn (p : Circuit) :
    Physical.turn p p.length=∫ x in (0:ℝ)..p.z.period, p.z.k x := by
  rw [Physical.turn,Circuit.length,mul_div_cancel₀ _ p.Ap.ne']
  rfl

variable {a b t : ℝ} (z : Pitch.Orbit a b) (u : 0<t)

theorem scale_turn :
    (∫ x in (0:ℝ)..(z.rescale t u).period, (z.rescale t u).k x)=
    ∫ x in (0:ℝ)..z.period, z.k x := by
  change (∫ x in (0:ℝ)..z.period/t, t*z.k (t*x))=_
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left _ u.ne',
    mul_zero,mul_div_cancel₀ _ u.ne',smul_eq_mul,mul_inv_cancel_left₀ u.ne']

theorem scale_minimum {v : ℝ} (j : IsLeast (range (size (z.rescale t u))) v) :
    t^2*sInf (range (size z))=v := by
  obtain ⟨s,e⟩ := j.1
  rw [rescaled_size] at e
  have a : IsLeast (range (size z)) (size z (t*s)) := by
    refine ⟨mem_range_self _,?_⟩
    rintro _ ⟨x,rfl⟩
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos u)
    have h := j.2 (mem_range_self (f:=size (z.rescale t u)) (x/t))
    rwa [rescaled_size,mul_div_cancel₀ _ u.ne',←e] at h
  rw [a.csInf_eq,e]

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.least_value
#print axioms ClosedSimilarity.Limits.Selected.Gap.scale_turn
#print axioms ClosedSimilarity.Limits.Selected.Gap.scale_minimum
