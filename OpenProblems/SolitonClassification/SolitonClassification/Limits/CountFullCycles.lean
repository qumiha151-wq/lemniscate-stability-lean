import SolitonClassification.Limits.IntegerWind
import SolitonClassification.Limits.SignChanges

/-! # Each full phase cycle contributes exactly two simple zeros -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Motion.Chart
variable {z : Motion} (a : z.Chart)

def index (t : ℝ) := z.phaseAt (a.time.symm t)/(cycle/2)

theorem index_cont : Continuous a.index := by
  unfold index phaseAt
  exact (((a.time.symm.continuous.const_mul _).add_const _).div_const _)

theorem index_strict : StrictMono a.index := fun _ _ h =>
  div_lt_div_of_pos_right (add_lt_add_left
    (mul_lt_mul_of_pos_left (a.time.symm.strictMono h) z.rate_pos) _)
    (div_pos cycle_pos two_pos)

theorem index_roots {Z : Set ℝ} (h : RootChoice z Z) (x : ℝ) :
    x∈Z ↔ ∃ n : ℤ, a.index x=n := by
  have m := a.position (a.time.symm x)
  rw [a.time.apply_symm_apply] at m
  have k : z.K x=0 ↔ z.m x=0 := by
    rw [Motion.m,div_eq_zero_iff,or_iff_left (z.r_pos (a.live x)).ne']
  simp only [h.strong (a.live x),k,m,M_zero_iff,index,div_eq_iff (div_pos cycle_pos two_pos).ne']

theorem index_count {s t : ℝ} (l : s≤t) {n : ℕ}
    (i : a.time.symm t=a.time.symm s+n*z.step) {Z : Set ℝ} (h : RootChoice z Z) :
    (Ico s t ∩ Z).Finite ∧ (Ico s t ∩ Z).ncard=2*n := by
  apply count_integral_advance l a.index_cont.continuousOn (a.index_strict.strictMonoOn _)
    (fun x _ => a.index_roots h x)
  rw [index,index,i,phaseAt,phaseAt,step]
  have j := z.rate_pos
  have c := cycle_pos
  push_cast;field_simp;ring

end Motion.Chart

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Motion.Chart.index_count
