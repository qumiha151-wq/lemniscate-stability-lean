import SolitonClassification.Gap.ErrorDegrees

/-! # One uniform constant for the primitive and derivative estimates. -/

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

def Limited (c : ℝ) (n : ℕ) (f : Support → ℝ → ℝ) :=
  ∀ (s : Support) t, |f s t|≤c*s.height t^n

structure Bounds (c : ℝ) : Prop where
  large : 1≤c
  pr : Limited c 1 fun s => radialP s.A
  pt : Limited c 1 fun s => bearingP s.A
  px : Limited c 2 fun s => alongP s.A s.p.a s.p.b
  py : Limited c 2 fun s => normalP s.A s.p.a s.p.b
  ex : Limited c 3 fun s => remX s.A s.p.a s.p.b
  ey : Limited c 3 fun s => remY s.A s.p.a s.p.b
  ew : Limited c 2 fun s => remW s.A s.p.a s.p.b
  et : Limited c 2 fun s => remΨ s.A s.p.a s.p.b

theorem Size.eventually {n : ℕ} {f : Support → ℝ → ℝ} (h : Size n f) :
    ∀ᶠ c in atTop, Limited c n f := by
  obtain ⟨C,_,v⟩ := h
  filter_upwards [eventually_ge_atTop C] with c a s t
  exact (v s t).trans (mul_le_mul_of_nonneg_right a (pow_nonneg (s.hp t).le _))

theorem uniform_bounds : ∀ᶠ c in atTop, Bounds c := by
  filter_upwards [eventually_ge_atTop (1:ℝ),Size.pr.eventually,Size.pt.eventually,
    Size.px.eventually,Size.py.eventually,Size.ex.eventually,Size.ey.eventually,
    Size.ew.eventually,Size.et.eventually] with c i a b d e f g h j
  exact ⟨i,a,b,d,e,f,g,h,j⟩

noncomputable def budget : ℝ := Classical.choose uniform_bounds.exists

theorem bound : Bounds budget := Classical.choose_spec uniform_bounds.exists
theorem budget_pos : 0<budget := zero_lt_one.trans_le bound.large

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.uniform_bounds
#print axioms ClosedSimilarity.Limits.Selected.Gap.bound
