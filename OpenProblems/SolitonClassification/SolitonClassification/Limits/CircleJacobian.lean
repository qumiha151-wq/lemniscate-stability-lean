import SolitonClassification.Limits.LinearPeriod

/-! # The full averaged variational matrix at either orientation of the circle -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Phased

def circle (q : ℝ) : State := (0,q,1,1,0)

def jacobian (q : ℝ) (d : State) :=
  triple (γ*A d+γ*W d-2*q*Y d/3) (γ*B d+q*X d/3) (-2*X d/3)

theorem circle_d {q : ℝ} (h : q^2=3*γ) {g : ℝ → State} {t : ℝ} {d : State}
    (u : g t=circle q) (m : HasDerivAt g d t) :
    HasDerivAt (mean ∘ g) (jacobian q d) t := by
  have x := left_d m
  have y := left_d (right_d m)
  have w := left_d (right_d (right_d m))
  have a := left_d (right_d (right_d (right_d m)))
  have b := right_d (right_d (right_d (right_d m)))
  have i : (g t).2.2.1≠0 := by rw [u];exact one_ne_zero
  have j := mul_ne_zero (by norm_num : (3:ℝ)≠0) i
  have k : √((g t).2.2.1)≠0 := by rw [u];simp [circle]
  have e := (a.const_mul γ).sub ((y.pow 2).div (w.const_mul 3) j)
  have f := (b.const_mul γ).add ((x.mul y).div (w.const_mul 3) j)
  have r := (x.const_mul (-2)).div_const 3
  apply (((w.sqrt i).inv k).smul (e.prodMk (f.prodMk (r.prodMk
    ((hasDerivAt_const t (0:ℝ)).prodMk (hasDerivAt_const t (0:ℝ))))))).congr_deriv
  simp only [u,circle,jacobian,triple,A,B,W,X,Y,Pi.inv_apply,Pi.add_apply,Pi.sub_apply,
    Pi.div_apply,Pi.pow_apply,Pi.mul_apply,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul,Real.sqrt_one,inv_one,h]
  ext <;> norm_num <;> ring

theorem circle_matrix {q : ℝ} (h : q^2=3*γ) (d : State) :
    fderiv ℝ mean (circle q) d=jacobian q d := by
  let g (t : ℝ) := circle q+t • d
  have e : g 0=circle q := by simp [g]
  have k : HasDerivAt g d 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const d).const_add (circle q))
  have m : ContDiffAt ℝ 1 mean (g 0) := by
    have p : 0<(g 0).2.2.1 := by rw [e];exact zero_lt_one
    unfold mean triple W X Y A B
    fun_prop (disch := positivity)
  have i := ((m.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 k).unique
    (circle_d h e k)
  rw [e] at i
  exact i

end Phased

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Phased.circle_matrix
