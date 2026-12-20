import LengthGrowth.Inflections.DoubleCut

/-! # A six-inflection criterion for independently truncated ends and arbitrary material labels -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Inflections
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront

open LengthGrowth.RotatingFront.Rows
open LengthGrowth.RotatingFront.Rows.Join


variable {a : Profile} {M L : ℝ} {u q K : ℝ → ℝ}

def across (M L z : ℝ) := (M+L)/2*z - M

theorem across_arc (i : 0 < M+L) : ArcMap (across M L) (-M) L := by
  refine ⟨by simp [across],by unfold across; ring,by unfold across; fun_prop,?_⟩
  intro z _
  rw [show deriv (across M L) z = (M+L)/2 by
    unfold across
    simpa only [mul_one] using (((hasDerivAt_id' z).const_mul ((M+L)/2)).sub_const M).deriv]
  positivity

theorem Clear.six_ends (h : Clear a) (ha : Matching.Front a) (m : 384 ≤ M) (l : 384 ≤ L)
    (d : Differentiable ℝ u) (v : ∀ x ∈ Icc (-M) L, |u x| ≤ 1/100)
    (w : ∀ x ∈ Icc (-48:ℝ) 48, |deriv u x| ≤ 1/100)
    (y : ArcMap q (-M) L) {Z : ℝ → ℝ} {c : ℝ}
    (z : ∀ x, HasDerivAt Z (deriv Z x) x) (p : ∀ x, 0 < deriv Z x)
    (e : ∀ x, Z (x+4) = Z x+4) (i : c ≠ 0) :
    SixSimple (fun x => c*folded ((joinedCut a M L+u) ∘ q) (Z x)) := by
  have r := (h.safe_cut ha m l).roots (h.robust ha) (by linarith) (by linarith) d v w
  exact (r.reparam y).six.change z p e i

theorem two_end_count :
    ∃ a : Profile, Matching.Front a ∧ Clear a ∧
      ∀ {M L : ℝ}, 384 ≤ M → 384 ≤ L → ∀ u : ℝ → ℝ, Differentiable ℝ u →
      (∀ x ∈ Icc (-M) L, |u x| ≤ 1/100) →
      (∀ x ∈ Icc (-48:ℝ) 48, |deriv u x| ≤ 1/100) →
      SixSimple (folded ((joinedCut a M L + u) ∘ across M L)) := by
  obtain ⟨a,p,c⟩ := clear_profile
  refine ⟨a,p,c,?_⟩
  intro M L m l u d v w
  have r := (c.safe_cut p m l).roots (c.robust p) (by linarith) (by linarith) d v w
  exact (r.reparam (across_arc (by linarith))).six

end LengthGrowth.Inflections

#print axioms LengthGrowth.Inflections.across_arc
#print axioms LengthGrowth.Inflections.Clear.six_ends
#print axioms LengthGrowth.Inflections.two_end_count
