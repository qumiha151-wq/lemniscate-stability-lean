import SolitonClassification.Limits.SectionValue

/-! # The differential of the corrected quantity measures the active mode -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

namespace Response
open Phased

theorem anchor_zero (q : ℝ) (z : State) :
    anchor q (0,z)=(Phased.W z:ℂ)*((3*γ:ℝ)+
      ((coord z).1+(↑(coord z).2:ℂ)*Complex.I)^2) := by
  simp only [anchor,coreRe,coreIm,f₀,g₀,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,zero_div,zero_mul,add_zero]
  push_cast
  linear_combination -(Phased.W z:ℂ)*(coord z).2^2*Complex.I_sq

theorem anchor_d {q : ℝ} (s : q^2=3*γ) (z : State) :
    fderiv ℝ (anchor q) (0,circle q) (0,z)=2*(q:ℂ)*Complex.I*forward q z := by
  let f := fun t : ℝ => circle q+t • z
  have d : HasDerivAt f z 0 := by
    simpa only [one_smul] using!
      ((hasDerivAt_id' (0:ℝ)).smul_const z).const_add (circle q)
  have i : f 0=circle q := by simp [f]
  have u : HasDerivAt (coord ∘ f) (direction q z) 0 := by
    rw [←coord_d]
    have k : HasFDerivAt coord (fderiv ℝ coord (circle q)) (f 0) := by
      rw [i]
      exact ((coord_smooth (z:=circle q) zero_lt_one).differentiableAt (by norm_num)).hasFDerivAt
    exact k.comp_hasDerivAt 0 d
  have v : HasFDerivAt (anchor q) (fderiv ℝ (anchor q) (0,circle q)) (0,f 0) := by
    rw [i]
    exact ((anchor_cd q (v:=(0,circle q)) zero_lt_one).differentiableAt
      (by norm_num)).hasFDerivAt
  apply (v.comp_hasDerivAt (0:ℝ) ((hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk d)).unique
  simp only [Function.comp_def,anchor_zero]
  have k := (left_d (right_d (right_d d))).ofReal_comp
  have w := ((left_d u).ofReal_comp.add ((right_d u).ofReal_comp.mul_const Complex.I)).pow 2
  apply (k.mul (w.const_add (↑(3*γ:ℝ):ℂ))).congr_deriv
  simp only [Function.comp_apply,Pi.add_apply,Pi.pow_apply,i,coord_at,direction,forward,
    ←s]
  simp only [circle]
  push_cast;ring_nf
  simp only [Complex.I_sq]
  ring

end Response

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Response.anchor_zero
#print axioms ClosedSimilarity.Limits.Selected.Response.anchor_d
