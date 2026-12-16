import SolitonClassification.MomentTangent
import SolitonClassification.MomentCycle

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

namespace Images

variable {c : ClosedUnitFrenetCurve} {A B : ℂ}

theorem symmetry_constant (e : ∀ s, det (tangent c s) (A*pos c s+B)=0) :
    (A=0 ∧ B=0) ∨ ∀ t, c.k t=c.k 0 := by
  let x := fun s => A.re*c.x s-A.im*c.y s+B.re
  let y := fun s => A.re*c.y s+A.im*c.x s+B.im
  let U := fun s => x s*c.tx s+y s*c.ty s
  let W := fun s => -x s*c.ty s+y s*c.tx s
  have z (s) : W s=0 := by
    specialize e s
    simp only [det,tangent,pos,plane_re,plane_im,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im] at e
    unfold W x y
    linarith
  have dx (s) : HasDerivAt x (A.re*c.tx s-A.im*c.ty s) s :=
    (((c.dx s).const_mul A.re).sub ((c.dy s).const_mul A.im)).add_const _
  have dy (s) : HasDerivAt y (A.re*c.ty s+A.im*c.tx s) s :=
    (((c.dy s).const_mul A.re).add ((c.dx s).const_mul A.im)).add_const _
  have du (s) : HasDerivAt U A.re s := by
    apply (((dx s).mul (c.dtx s)).add ((dy s).mul (c.dty s))).congr_deriv
    have f:=z s
    unfold W at f
    linear_combination A.re*(c.unit s)+c.k s*f
  have dw (s) : HasDerivAt W (A.im-c.k s*U s) s := by
    apply (((dx s).neg.mul (c.dty s)).add ((dy s).mul (c.dtx s))).congr_deriv
    simp only [Pi.neg_apply,U]
    linear_combination A.im*(c.unit s)
  have pr : Function.Periodic U c.period := fun s => by
    simp only [U,x,y,c.periodic_tx s,c.periodic_ty s,c.periodic_x s,c.periodic_y s]
  obtain ⟨_,r⟩ := cycle_zero c.period_pos pr du
  have w0 : W=fun _ => 0 := funext z
  have fix (s) : U s=U 0 := is_const_of_deriv_eq_zero (f:=U)
    (fun t => (du t).differentiableAt) (fun t => (du t).deriv.trans r) s 0
  have f (s) : c.k s*U 0=A.im := by
    have q := (dw s).deriv
    rw [w0,deriv_const,fix] at q
    exact (sub_eq_zero.mp q.symm).symm
  by_cases a : U 0=0
  · left
    have b : A.im=0 := by simpa [a] using (f 0).symm
    have u := a
    have v := z 0
    simp only [U,W,x,y,r,b,zero_mul,sub_zero,zero_add] at u v
    refine ⟨Complex.ext r b,Complex.ext ?_ ?_⟩
    · simp only [Complex.zero_re]
      linear_combination c.tx 0*u - c.ty 0*v - B.re*(c.unit 0)
    · simp only [Complex.zero_im]
      linear_combination c.ty 0*u + c.tx 0*v - B.im*(c.unit 0)
  · exact Or.inr fun s => mul_right_cancel₀ a ((f s).trans (f 0).symm)

end Images

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.Images.symmetry_constant
