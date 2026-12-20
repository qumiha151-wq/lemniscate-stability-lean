import SolitonClassification.Gap.UniformDirection

/-! # The minimum physical stress cubed is at most a multiple of the maximum for zero total turn. -/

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

open Radius

theorem physical_minimum (p : Profile) :
    IsLeast (range (stress p.c)) (p.H*p.minimumStress) := by
  obtain ⟨s,_,e,d⟩ := p.least_stress
  constructor
  · refine ⟨p.arcAt s,?_⟩
    rw [←e,p.slow_size,p.A_sq,mul_div_cancel₀ _ p.Hp.ne']
  · rintro _ ⟨t,rfl⟩
    have v := d ((t-p.o)/p.A)
    rw [p.slow_size,Profile.arcAt,mul_div_cancel₀ _ p.Ap.ne',add_sub_cancel,p.A_sq,
      le_div_iff₀ p.Hp,mul_comm p.minimumStress] at v
    exact v

theorem physical_zero_bound :
    ∃ C : ℝ, 0<C ∧ ∀ p : Profile, ∀ l : ℝ, p.SupportLap l → p.totalTurn l=0 →
      (sInf (range (stress p.c)))^3≤C*p.H := by
  obtain ⟨C,i,h⟩ := zero_turn_bound
  refine ⟨C,i,fun p l k v => ?_⟩
  have y := h p.circuit l (p.circuit_lap k) ((p.circuit_turn k).trans v)
  rw [p.circuit_min,p.mark] at y
  rw [(physical_minimum p).csInf_eq,mul_pow]
  linarith only [mul_le_mul_of_nonneg_right y p.Hp.le]

theorem zero_winding :
    ∃ C : ℝ, 0<C ∧ ∀ p : Profile, p.rotation=0 →
      (sInf (range (stress p.c)))^3≤C*stress p.c p.o := by
  obtain ⟨C,i,h⟩ := physical_zero_bound
  exact ⟨C,i,fun p v => h p _ p.lap ((full_turn p).trans v)⟩

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.physical_zero_bound
#print axioms ClosedSimilarity.Limits.Selected.Gap.zero_winding
