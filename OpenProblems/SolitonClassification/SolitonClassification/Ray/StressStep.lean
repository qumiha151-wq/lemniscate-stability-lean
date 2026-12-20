import SolitonClassification.Ray.SupportBand

/-! # Local normalization on an inverse-frequency interval -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

def sample (s r u : ℝ) := s + u/r

structure Step (x : Shot) (N s r ε : ℝ) : Prop where
  zone : Band x N s (s + 1/r) ε
  pos : 0 < r
  space : N ≤ r^3
  initial : ‖x.S s‖ ≤ r^2

namespace Step

variable {x : Shot} {N s r ε : ℝ} (z : Step x N s r ε)
include z

theorem time {u : ℝ} (i : u ∈ Icc 0 1) : sample s r u ∈ Icc s (s + 1/r) :=
  ⟨le_add_of_nonneg_right (div_nonneg i.1 z.pos.le),
    add_le_add le_rfl (div_le_div_of_nonneg_right i.2 z.pos.le)⟩

theorem stress {u : ℝ} (i : u ∈ Icc 0 1) : ‖x.S (sample s r u)‖ ≤ 3*r^2 := by
  have l := z.time i
  have y := Shot.stress_lip (x := x) (N := N) l.1
    (fun t h => (z.zone.radius t ⟨h.1,h.2.trans l.2⟩).2)
  have e : 2*N/r ≤ 2*r^2 := (div_le_iff₀ z.pos).mpr (by linarith [z.space])
  have w := mul_le_mul_of_nonneg_left (show sample s r u - s ≤ 1/r by linarith [l.2])
    (by linarith [z.zone.size] : 0 ≤ 2*N)
  rw [← mul_div_assoc,mul_one] at w
  linarith only [w,e,z.initial,y]

theorem bounds {u : ℝ} (i : u ∈ Icc 0 1) :
    |x.k (sample s r u)/r| ≤ 3 ∧ |x.v (sample s r u)/r^2| ≤ 3 ∧
    |-(x.F (sample s r u)/N)| ≤ 2 ∧ |x.G (sample s r u)/N| ≤ 2 := by
  have v := z.pos
  have p := z.zone.size
  have a := x.components (sample s r u)
  have h := (z.zone.radius _ (z.time i)).2
  simp only [abs_div,abs_neg,abs_pow,abs_of_pos v,abs_of_pos p,div_le_iff₀ v,div_le_iff₀ p,
    div_le_iff₀ (by positivity : 0 < r^2)]
  refine ⟨?_,a.2.2.2.trans (z.stress i),a.1.trans h,a.2.1.trans h⟩
  have d : x.k (sample s r u)^2 ≤ (3*r)^2 := by
    linarith only [a.2.2.1,z.stress i,sq_nonneg r]
  simpa [abs_of_pos v] using sq_le_sq.mp d

end Step

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Step.stress
#print axioms ClosedSimilarity.Limits.Ray.Step.bounds
