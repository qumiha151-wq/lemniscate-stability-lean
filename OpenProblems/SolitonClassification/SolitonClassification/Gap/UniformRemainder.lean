import SolitonClassification.Gap.EnergyReturn

/-! # Global fourth-order error control for the energy derivative -/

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

theorem Estimate.limited {F : Support → ℝ → ℂ} {n : ℕ} (h : RegularSize n F) :
    ∃ C : ℝ, 0<C ∧ ∀ s t, ‖F s t‖≤C*s.height t^n := by
  simpa only [RegularSize,Estimate,mul_one] using h

theorem uniform_tail :
    ∃ C : ℝ, 0<C ∧ ∀ (s : Support) t,
      ‖s.tail t‖≤C*(|s.p.b| *s.height t+s.gain t*s.height t^4) := by
  obtain ⟨B,i,h⟩ := driven_remainder
  obtain ⟨A,j,g⟩ := Estimate.fourth.limited
  refine ⟨B+A,by positivity,fun s t => ?_⟩
  rw [Support.tail]
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (s.gain_pos _)]
  have u := mul_pos (s.gain_pos t) (pow_pos (s.hp t) 4)
  have v := mul_nonneg (abs_nonneg s.p.b) (s.hp t).le
  linarith only [h s t,mul_le_mul_of_nonneg_left (g s t) (s.gain_pos t).le,
    mul_nonneg j.le v,mul_pos i u]

theorem energy_law :
    ∃ C : ℝ, 0<C ∧ ∀ s : Support, s.E s.l=spin (2*s.α)*s.E 0 ∧
      ∀ t, HasDerivAt s.E ((s.σ t:ℂ)*s.p.D*s.phase t*s.weight t*(s.mean t+s.tail t)) t ∧
        ‖s.tail t‖≤C*(|s.p.b| *s.height t+s.gain t*s.height t^4) := by
  obtain ⟨C,i,b⟩ := uniform_tail
  exact ⟨C,i,fun s => ⟨s.E_return,fun t => ⟨s.E_d _,b s t⟩⟩⟩

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.energy_law
