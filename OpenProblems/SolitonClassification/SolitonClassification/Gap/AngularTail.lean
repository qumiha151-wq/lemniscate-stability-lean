import SolitonClassification.Gap.BoundedMultiplier

/-! # The true derivative error vanishes after division by the angular defect scale -/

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

namespace Directed
variable {s : Support} (d : Directed s)
include d


theorem tail_bound {C : ℝ} (i : 0<C) (t : ℝ)
    (h : ‖s.tail t‖≤C*(|s.p.b| *s.height t+s.gain t*s.height t^4)) :
    ‖(s.κ t:ℂ)*s.tail t‖≤320*ceiling^2*C*(|s.p.b|+s.gain t*s.height t) := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans ?_
  have j := s.hp t
  have l := s.gain_pos t
  have r : s.height t≤s.height t^3 := by
    exact le_self_pow₀ (s.one_height _) (by decide)
  calc
    _ ≤ |s.κ t| *(C*(|s.p.b| *s.height t^3+s.gain t*s.height t^4)) := by gcongr
    _ = |s.κ t| *s.height t^3*C*(|s.p.b|+s.gain t*s.height t) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (d.κ_bound _) i.le)
      (by positivity)

end Directed

namespace Regime
variable {s : ℕ → Support} (a : Regime s)
include a

theorem tail (t : ℕ → ℝ) :
    Tendsto (fun n => ((s n).κ (t n):ℂ)*(s n).tail (t n)) atTop (𝓝 0) := by
  obtain ⟨C,i,b⟩ := uniform_tail
  have h := (a.step.small.add (a.small t)).const_mul (320*ceiling^2*C)
  rw [zero_add,mul_zero] at h
  exact complex_zero h fun n => (a.directed n).tail_bound i _ (b _ _)

end Regime

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Regime.tail
