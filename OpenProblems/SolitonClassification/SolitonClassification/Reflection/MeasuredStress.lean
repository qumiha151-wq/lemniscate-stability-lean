import SolitonClassification.Reflection.StressComparison

/-! # Uniform convergence of the peak and the minimum for any reduced closing data -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

namespace Sequence
variable {a : ℝ} {P : ℕ → Journey} (b : Sequence a P)
include b

theorem peak_limit {ε : ℝ} (i : 0<ε) :
    ∀ᶠ j in atTop, ∀ {m n : ℕ} (h : RationalTurn (P j).turn m n),
      1≤((P j).realize h).H/(P j).R^2 ∧ ((P j).realize h).H/(P j).R^2<1+ε := by
  filter_upwards [b.stress_range i] with j u m n h
  have v := sq_pos_of_pos (P j).Rp
  refine ⟨(one_le_div v).mpr ((P j).stress_lower h),?_⟩
  rw [(P j).peak_value h,mul_div_cancel_left₀ _ v.ne']
  exact (u _).2

theorem measured_limit {ε : ℝ} (i : 0<ε) :
    ∀ᶠ j in atTop, ∀ {m n : ℕ} (h : RationalTurn (P j).turn m n),
      |((P j).realize h).minimumStress-a^2|<ε := by
  have d : 0<ε/2 := by positivity
  filter_upwards [b.stress_range d,b.peak_limit d,b.close_w d] with j k y w m n h
  let p := P j
  let q := p.realize h
  have v := sq_pos_of_pos p.Rp
  obtain ⟨t,l⟩ := p.min_occurs h
  have f (x : ℝ) : q.minimumStress≤p.arc.w x := by
    apply le_of_mul_le_mul_left _ v
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (p.stress_lower h) (p.min_nonneg h)).trans
      (p.at_minimum h _)
  have u : q.minimumStress≤1 := by simpa only [p.w_zero] using f 0
  have e := mul_le_mul_of_nonneg_left (y h).2.le (p.min_nonneg h)
  rw [←mul_div_assoc,l,mul_div_cancel_left₀ _ v.ne'] at e
  have r := (abs_lt.mp (w 1 (right_mem_Icc.mpr zero_le_one))).2
  rw [baseline_one b.ratio] at r
  change |q.minimumStress-a^2|<ε
  rw [abs_lt]
  constructor
  · nlinarith only [e,(k t).1,mul_le_mul_of_nonneg_right u d.le]
  linarith only [f 1,r,i]

end Sequence

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Sequence.peak_limit
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Sequence.measured_limit
