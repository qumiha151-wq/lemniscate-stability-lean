import Migration.Carrier.BendingContinuity

/-! # Spatial derivatives up to the boundary of a finite time interval -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Gap
open Repeat
variable {v : ℂ} {X Y U V : ℝ → ℂ} {a b c r B : ℝ}
variable {F : ℝ → ℝ → ℂ} {R s : ℝ}

def strip (R : ℝ) := Icc 0 R ×ˢ (univ : Set ℝ)

theorem trace {n : ℕ∞ω} (h : ContDiffOn ℝ n (Function.uncurry F) (strip R))
    (t : s ∈ Icc 0 R) : ContDiff ℝ n (F s) :=
  h.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => ⟨t,mem_univ _⟩)

theorem spatial {m n : ℕ∞ω} (p : 0 < R)
    (h : ContDiffOn ℝ n (Function.uncurry F) (strip R)) (l : m + 1 ≤ n) :
    ContDiffOn ℝ m (Function.uncurry (fun s => deriv (F s))) (strip R) := by
  have d : UniqueDiffOn ℝ (strip R) := (uniqueDiffOn_Icc p).prod uniqueDiffOn_univ
  have k : n ≠ 0 := by
    have a : 1 ≤ n := le_trans (le_add_self) l
    exact ne_of_gt (lt_of_lt_of_le (by decide) a)
  apply ((h.fderivWithin d l).clm_apply (contDiffOn_const (c := ((0,1):ℝ × ℝ)))).congr
  rintro ⟨s,x⟩ t
  have j := (h.differentiableOn k _ t).hasFDerivWithinAt
  have i : HasDerivAt (fun r => (s,r)) ((0,1):ℝ × ℝ) x :=
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) s x).hasDerivAt
  exact (j.comp_hasDerivAt x i (Eventually.of_forall (fun _ => ⟨t.1,mem_univ _⟩))).deriv

end Gap

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Gap.trace
#print axioms MigrationGeometry.Carrier.Gap.spatial
