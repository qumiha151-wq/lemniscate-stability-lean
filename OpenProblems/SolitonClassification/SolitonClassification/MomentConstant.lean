import SolitonClassification.MomentTangent

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

namespace Images

variable {c : ClosedUnitFrenetCurve}

theorem stationary_function {f : ℝ → ℝ} (h : ∀ s, HasDerivAt f 0 s) (s : ℝ) :
    f s=f 0 :=
  is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) s 0

theorem constant_profile (h : ∀ s, c.k s=c.k 0) :
    ∃ a b u w, Fits c a b u w := by
  let K := c.k 0
  let F := K^3/2
  let a := F*K
  let X := fun s => F*c.ty s-a*c.x s
  let Y := fun s => -F*c.tx s-a*c.y s
  have k : c.k=fun _ => K := funext h
  have v : c.v=fun _ => 0 := by
    funext s
    have z := (c.dk s).deriv
    rw [k,deriv_const] at z
    exact z.symm
  have w (s) : c.w s=0 := by
    have z := (c.dv s).deriv
    rw [v,deriv_const] at z
    exact z.symm
  have x (s) : HasDerivAt X 0 s := by
    apply (((c.dty s).const_mul F).sub ((c.dx s).const_mul a)).congr_deriv
    simp only [a,k];ring
  have y (s) : HasDerivAt Y 0 s := by
    apply (((c.dtx s).const_mul (-F)).sub ((c.dy s).const_mul a)).congr_deriv
    simp only [a,k];ring
  refine ⟨a,0,X 0,Y 0,fun s => ?_⟩
  rw [←stationary_function x s,←stationary_function y s,c.positionForce_eq,
    ClosedUnitFrenetCurve.force,w,k]
  simp only [X,Y,F,ClosedUnitFrenetCurve.normalSupport]
  linear_combination -(K^3/2)*(c.unit s)

theorem inferred {A B : ℂ} {r : ℝ} (nz : r≠0)
    (g : ∀ s, det (tangent c s) (A*pos c s+B)= -r*c.force s) :
    Fits c (A.re/r) (A.im/r) (B.re/r) (B.im/r) := by
  intro s
  have t := g s
  simp only [det,tangent,pos,plane_re,plane_im,Complex.add_re,
    Complex.add_im,Complex.mul_re,Complex.mul_im] at t
  rw [c.positionForce_eq,ClosedUnitFrenetCurve.normalSupport,ClosedUnitFrenetCurve.tangentSupport]
  apply mul_left_cancel₀ nz
  field_simp
  linarith only [t]

end Images

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.Images.constant_profile
#print axioms ClosedSimilarity.ShapeMoments.Images.inferred
