import Migration.Carrier.SecantRegular
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! # A full fan of chords lies in a single argument chart at a supporting point -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Degree
open Gap Repeat
variable {X : ℝ → ℂ} {x y h : ℝ}

variable (p : Embedded X) (k : ∀ y, (X x).re ≤ (X y).re)
include p k

theorem vertical : (deriv X x).re = 0 := by
  have s : IsLocalMin (Complex.reCLM ∘ X) x := Eventually.of_forall k
  exact s.hasDerivAt_eq_zero (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
    (p.reg.differentiable (by decide) x).hasDerivAt)

theorem right_half (d : h ∈ cell) : 0 ≤ (secant X x h).re := by
  rcases d.1.eq_or_lt with e|l
  · rw [← e,secant_zero,vertical p k]
  rcases d.2.eq_or_lt with e|r
  · rw [e,secant_end p,Complex.neg_re,vertical p k,neg_zero]
  obtain ⟨a,b,v⟩ := secant_eq p x ⟨l,r⟩
  have j := congrArg Complex.re v
  rw [Complex.smul_re,smul_eq_mul,Complex.sub_re] at j
  exact nonneg_of_mul_nonneg_right (j.ge.trans' (sub_nonneg.mpr (k _))) b

theorem single_chart (d : h ∈ cell) : secant X x h ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  rcases (right_half p k d).eq_or_lt with a|a
  · exact Or.inr fun e => secant_ne p x d (Complex.ext a.symm e)
  exact Or.inl a

theorem half_turn :
    (secant X x (2*π)).arg = (secant X x 0).arg + π ∨
      (secant X x (2*π)).arg = (secant X x 0).arg - π := by
  rw [secant_end p,secant_zero]
  have d : (deriv X x).im ≠ 0 := fun y => p.regular x (Complex.ext (vertical p k) y)
  rcases d.lt_or_gt with u|u
  · exact Or.inl (Complex.arg_neg_eq_arg_add_pi_of_im_neg u)
  exact Or.inr (Complex.arg_neg_eq_arg_sub_pi_of_im_pos u)

end Degree

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Degree.single_chart
#print axioms MigrationGeometry.Carrier.Degree.half_turn
