import SolitonClassification.Sheets.LocalExhaustion

/-! # On one bounded sheet the limiting phase determines the parameter -/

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

namespace Series

open LocalArc

theorem same_ordinate {F : ℕ → ℝ → ℝ} {a : ℝ}
    (d : ∀ᶠ n in atTop, Differentiable ℝ (F n))
    (h : ∀ᶠ z in focus a, 0<deriv (F z.1) z.2)
    {x y : ℕ → ℝ} (l : Tendsto x atTop (𝓝 a)) (r : Tendsto y atTop (𝓝 a))
    (p : ∀ᶠ n in atTop, F n (x n)=F n (y n)) :
    x =ᶠ[atTop] y := by
  obtain ⟨J,k,q⟩ := small_product (P:=fun n t => 0<deriv (F n) t) h
  obtain ⟨u,v,b,e⟩ := small_box k
  have m := Icc_mem_nhds b.1 b.2
  filter_upwards [d,p,l.eventually m,r.eventually m,q] with n i w c s t
  exact (strict_rise i (convex_Icc u v) (fun z j => t _ (e j))).injOn c s w

theorem single_match {f : ℕ → Track} {z : Frame} {a b : ℝ} {x y : ℕ → ℝ}
    (u : Centered f z 0) (v : Moving f z) (i : 0<z.1.2) (j : a∈Icc (-crest) crest)
    (l : Tendsto x atTop (𝓝 a)) (r : Tendsto y atTop (𝓝 b))
    (p : ∀ᶠ n in atTop, (f n).X (x n)=(f n).X (y n) ∧ (f n).Y (x n)=(f n).Y (y n)) :
    x =ᶠ[atTop] y := by
  have h := tendsto_nhds_unique_of_eventuallyEq (u.x.follow l) (u.x.follow r)
    (p.mono fun _ q => q.1)
  have w := factor_pos i
  have g : a=b := travel_strict.injective (mul_left_cancel₀ w.ne' (add_right_cancel h))
  subst b
  obtain ⟨m,n⟩ := v.speed a
  by_cases k : M a=0
  · have z' := (zero_rise j).mp k
    have y₁ : 0<V a := by rw [z',V_at_start];norm_num
    exact same_ordinate (v.diff.mono fun _ q => q.2) (n.eventually (lt_mem_nhds (by positivity)))
      l r (p.mono fun _ q => q.2)
  · exact same_ordinate (v.diff.mono fun _ q => q.1) (m.eventually (lt_mem_nhds (by positivity)))
      l r (p.mono fun _ q => q.1)

end Series

end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Series.single_match
