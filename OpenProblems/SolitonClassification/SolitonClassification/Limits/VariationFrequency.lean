import SolitonClassification.Limits.HarmonicPeriod

/-! # Project the fixed-parameter variational dynamics to frequency twice omega -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Phased

namespace LinearPeriod
variable {q L : ℝ} {D : ℝ → State} (a : LinearPeriod (circle q) L D)
    (h : q^2=3*γ)
include a h

theorem matrix_d (t : ℝ) :
    HasDerivAt D (triple
      (γ*W (D t)-2*q*Y (D t)/3) (q*X (D t)/3) (-2*X (D t)/3)) t := by
  have j := a.law t
  have i : A (D t)=0 := congrArg Prod.fst (a.fixed t)
  have k : B (D t)=0 := congrArg Prod.snd (a.fixed t)
  rwa [circle_matrix h,jacobian,i,k,mul_zero,zero_add,zero_add] at j

theorem oscillator (t : ℝ) :
    HasDerivAt (fun t => γ*W (D t)-2*q*Y (D t)/3) (-((2*omega0)^2)*X (D t)) t := by
  have i := right_d (a.matrix_d h t)
  apply (((left_d (right_d i)).const_mul γ).sub
    (((left_d i).const_mul (2*q)).div_const 3)).congr_deriv
  simp only [triple]
  linear_combination -2/9*X (D t)*h + 4/3*X (D t)*freq

theorem active : ∃ t, X (D t)≠0 := by
  by_contra! j
  have e (t : ℝ) : HasDerivAt D 0 t := by
    have k := a.matrix_d h t
    have m := left_d k
    change HasDerivAt (fun x => X (D x)) (γ*W (D t)-2*q*Y (D t)/3) t at m
    simp only [j] at m
    rw [m.unique (hasDerivAt_const _ (0:ℝ)),j] at k
    simp [triple] at k
    exact k
  obtain ⟨x,_,y,_,b⟩ := a.varies
  rw [is_const_of_deriv_eq_zero (fun t => (e t).differentiableAt)
    (fun t => (e t).deriv) x y,sub_self,norm_zero] at b
  exact one_pos.not_ge b

end LinearPeriod

end Phased

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Phased.LinearPeriod.oscillator
#print axioms ClosedSimilarity.Limits.Phased.LinearPeriod.active
