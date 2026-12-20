import SolitonClassification.Transverse.ConeDifference

/-! # A lower bound on an infinite past excludes negative energy -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

theorem past_nonnegative {f : ℝ → ℝ} {x b : ℝ} (r : x ≤ b)
    (l : ∀ t ≤ b, -15 ≤ f t)
    (d : ∀ t ≤ b, ∃ z, HasDerivAt f z t ∧ 0 ≤ z ∧ -f t ≤ 5*z) : 0 ≤ f x := by
  by_contra! h
  let a := -f x/5
  have p : 0 < a := by unfold a;linarith
  have m (t) (i : t ≤ x) : f t ≤ f x := by
    apply rises i
    intro s j
    obtain ⟨z,k,c,_⟩ := d s (j.2.trans r)
    exact ⟨_,k,c⟩
  let y := x - 16/a
  have u : y ≤ x := sub_le_self _ (by positivity)
  have v := rises (f := fun t => f t-t*a) u (by
    intro t i
    obtain ⟨z,g,_,w⟩ := d t (i.2.trans r)
    refine ⟨_,g.sub ((hasDerivAt_id' t).mul_const a),?_⟩
    unfold a
    linarith only [w,m t i.2])
  have e : y*a = x*a-16 := by unfold y;field_simp
  linarith only [e,v,l y (u.trans r),h]

namespace Cone

theorem form_d {x a b c u v : ℝ} {A B C : ℝ → ℝ}
    (a₀ : A x = a) (b₀ : B x = b) (c₀ : C x = c)
    (h : HasDerivAt A b x) (k : HasDerivAt B (c+u) x) (l : HasDerivAt C (a+v) x) :
    HasDerivAt (fun t => form (A t) (B t) (C t)) (change a b c u v) x := by
  apply (((((h.add k).add l).pow 2).const_mul 2).sub
    ((((h.pow 2).add (k.pow 2)).add (l.pow 2)).const_mul 5)).congr_deriv
  simp only [Pi.add_apply,a₀,b₀,c₀,change]
  ring

end Cone

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.past_nonnegative
#print axioms ClosedSimilarity.Limits.Ray.Cone.form_d
