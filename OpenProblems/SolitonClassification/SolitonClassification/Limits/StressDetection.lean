import SolitonClassification.Limits.LocalStress

/-! # Uniform detection of normal load at the slow scale -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Profile

/-- A force spike must leave a nonvanishing stress in every fixed slow window.
The constant is independent of the contact point and of the full period. -/
theorem detect_stress {θ ε : ℝ} (t : 0<θ) (e : 0<ε) :
    ∃ δ>0, ∃ B, ∀ (p : Profile) (x : ℝ), B≤p.slow.h → θ ≤ |p.slow.F x| →
      ∃ y, |y-x| ≤ ε ∧ δ < p.slow.w y := by
  have l := zero_lt_one.trans_le universal_large
  obtain ⟨μ,g,R,h,f⟩ := local_stress (div_pos t l) (div_pos e l)
  refine ⟨μ*θ^2,by positivity,(R/θ)^2,fun p x i j => ?_⟩
  have u : R/θ ≤ p.A := (sq_le_sq₀ (div_pos h t).le p.Ap.le).mp i
  have b : θ ≤ ‖p.D*p.slow.Y x‖ := by rw [norm_mul];exact j.trans (p.slow.F_bound x)
  have k : ‖p.D*p.slow.Y x‖ ≤ universal := by
    rw [norm_mul]
    exact mul_le_mul p.generator_bound (p.position_bound x) (norm_nonneg _)
      (zero_le_one.trans scale_large)
  let r := p.loadAt (p.arcAt x)
  have m : p.A*θ ≤ r := by
    rw [show r = _ from p.load_scaled x]
    exact mul_le_mul_of_nonneg_left b p.Ap.le
  have n : r ≤ p.A*universal := by
    rw [show r = _ from p.load_scaled x]
    exact mul_le_mul_of_nonneg_left k p.Ap.le
  have o : R≤r := ((div_le_iff₀ t).mp u).trans m
  change θ ≤ |p.c.force (p.arcAt x)/p.A| at j
  rw [abs_div,abs_of_pos p.Ap,le_div_iff₀ p.Ap] at j
  have d : θ/universal*r ≤ |p.c.force (p.arcAt x)| := by
    rw [div_mul_eq_mul_div,div_le_iff₀ l]
    linarith [mul_le_mul_of_nonneg_left n t.le,mul_le_mul_of_nonneg_right j l.le]
  obtain ⟨s,v,w⟩ := f p (p.arcAt x) r rfl o d
  let y := (s-p.o)/p.A
  have eq : p.arcAt y = s := by unfold arcAt y;rw [mul_div_cancel₀ _ p.Ap.ne'];ring
  refine ⟨y,?_,?_⟩
  · apply le_of_mul_le_mul_left _ p.Ap
    rw [←abs_of_pos p.Ap,←abs_mul]
    have z : p.A*(y-x)=s-p.arcAt x := by rw [←eq,arcAt,arcAt];ring
    rw [z,abs_of_pos p.Ap]
    apply v.trans
    rw [div_mul_eq_mul_div,div_le_iff₀ l]
    linarith [mul_le_mul_of_nonneg_left n e.le]
  · rw [p.slow_size,eq,lt_div_iff₀ (sq_pos_of_pos p.Ap)]
    refine lt_of_le_of_lt ?_ w
    rw [mul_assoc,←mul_pow,mul_comm θ]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_pos p.Ap t).le m 2) g.le

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.detect_stress
