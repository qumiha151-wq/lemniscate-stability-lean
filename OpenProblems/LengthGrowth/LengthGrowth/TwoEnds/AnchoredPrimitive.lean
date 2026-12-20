import LengthGrowth.ActualFlow.ShortLinearized
import LengthGrowth.ActualFlow.CompactParameterIntegral

/-! # A fixed origin for signed integrals and the first variation of the bulk -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront

open Quarter
variable {u v : ℝ → ℝ}

def anchoredG (u : ℝ → ℝ) (s : ℝ) := G u s + u 0 * deriv u 0

def anchoredVariation (u v : ℝ → ℝ) (s : ℝ) :=
  variation u v s - deriv u 0 * v 0 + u 0 * deriv v 0

theorem anchoredG_zero (u : ℝ → ℝ) : anchoredG u 0 = 0 := by
  simp [anchoredG,G]

theorem line_deriv (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (t : ℝ) :
    deriv (fun r => u r + t * v r) = fun r => deriv u r + t * deriv v r := by
  funext r
  exact (((hu.differentiable one_ne_zero) r).hasDerivAt.add
    (((hv.differentiable one_ne_zero) r).hasDerivAt.const_mul t)).deriv

theorem affine_at (a b t : ℝ) : HasDerivAt (fun y => a + y * b) b t := by
  simpa using! ((hasDerivAt_id' t).mul_const b).const_add a

theorem bulk_at (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (s : ℝ) :
    HasDerivAt (fun t : ℝ => ∫ r in (0:ℝ)..s, (deriv u r + t * deriv v r)^2 +
      (1 - (u r + t * v r)^4)/2)
      (∫ r in (0:ℝ)..s, 2 * deriv u r * deriv v r - 2 * u r ^ 3 * v r) 0 := by
  let F (t r : ℝ) := (deriv u r + t * deriv v r)^2 + (1 - (u r + t * v r)^4)/2
  let D (t r : ℝ) := 2 * (deriv u r + t * deriv v r) * deriv v r - 2 * (u r + t * v r)^3 * v r
  have cu := hu.continuous
  have cv := hv.continuous
  have cp := (contDiff_one_iff_deriv.mp hu).2
  have cq := (contDiff_one_iff_deriv.mp hv).2
  have d (t r : ℝ) : HasDerivAt (fun y => F y r) (D t r) t := by
    have p := (affine_at (deriv u r) (deriv v r) t).pow 2
    have q := ((affine_at (u r) (v r) t).pow 4).const_sub 1
    apply (p.add (q.div_const 2)).congr_deriv
    unfold D
    ring
  have h := LengthGrowth.ActualFlow.hasDerivAt_intervalIntegral_of_continuousOn
    (F := F) (D := D) (a := 0) (b := s) isOpen_univ
    (by unfold F; fun_prop) (by unfold D; fun_prop)
    (fun t _ r _ => d t r) (mem_univ 0)
  simpa only [D,zero_mul,add_zero] using h

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.anchoredG_zero
#print axioms LengthGrowth.TwoEnds.bulk_at
