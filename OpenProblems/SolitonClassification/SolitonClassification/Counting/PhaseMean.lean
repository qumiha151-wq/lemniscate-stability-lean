import SolitonClassification.Counting.AxialDerivative

/-! # One mean value estimate works even for unbounded phase sequences -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Sheets
open Cycles Cycles.Discrete Reflection SlowStress Mirror

namespace Counting
open Series

theorem choose_tail {α : Type} [Nonempty α] {P : ℕ → α → Prop}
    (h : ∀ᶠ n in atTop, ∃ a, P n a) : ∃ x : ℕ → α, ∀ᶠ n in atTop, P n (x n) := by
  classical
  let x n := if e : ∃ a, P n a then e.choose else Classical.arbitrary α
  refine ⟨x,h.mono fun n y => ?_⟩
  simp only [x,dif_pos y]
  exact y.choose_spec

variable {s : Series} {x y a d β : ℕ → ℝ} {z : Frame} {θ : ℝ}

theorem small_inside (p : Tendsto (clockAt s x) atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, y n∈uIcc 0 (x n)) :
    Tendsto (clockAt s y) atTop (𝓝 0) := by
  apply ((tendsto_const_nhds (x:=(0:ℝ))).uIcc p).of_smallSets
  filter_upwards [h] with n a₁
  rw [clockAt,clockAt,←time_zero (s.p n)]
  have b := (time_strict (s.p n)).monotone
  rcases mem_uIcc.mp a₁ with q|q
  · exact mem_uIcc.mpr (.inl ⟨b q.1,b q.2⟩)
  · exact mem_uIcc.mpr (.inr ⟨b q.1,b q.2⟩)

theorem mean_point {F : ℝ → ℝ} (f : Differentiable ℝ F) (i : F 0=0) (B x : ℝ) :
    ∃ y∈uIcc 0 x, F x=B*travel x+(deriv F y-B*M y^2)*x := by
  have d : Differentiable ℝ (fun t => B*travel t) :=
    fun t => ((travel_d t).const_mul B).differentiableAt
  obtain ⟨y,h,k⟩ := LocalArc.rate_point (f.sub d) (convex_uIcc 0 x)
    left_mem_uIcc right_mem_uIcc
  have q := LocalArc.rate_mul (F-(fun t => B*travel t)) 0 x
  rw [k,((f y).hasDerivAt.sub ((travel_d y).const_mul B)).deriv] at q
  simp only [Pi.sub_apply,travel_zero,i,mul_zero,sub_zero] at q
  exact ⟨y,h,by linarith⟩

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.small_inside
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.mean_point
