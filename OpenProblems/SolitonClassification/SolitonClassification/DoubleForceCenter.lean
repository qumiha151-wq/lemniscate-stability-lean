import SolitonClassification.TangentLawGeometry
import SolitonClassification.CenterForceJets

noncomputable section
namespace ClosedSimilarity.ClosedUnitFrenetCurve
variable (C:ClosedUnitFrenetCurve)

/-- The two vanishing normal projections at a transverse double visit
determine the center of the given similarity generator. -/
theorem transverse_force_zero_center {a b:ℝ} (ha:0<a)
    (law:∀s,C.positionForce s= -a*C.normalSupport s-b*C.tangentSupport s) {l r:ℝ}
    (cx:C.x r=C.x l) (cy:C.y r=C.y l)
    (trans:C.tx l*C.ty r-C.ty l*C.tx r≠0)
    (fl:C.positionForce l=0) (fr:C.positionForce r=0) : C.x l=0 ∧ C.y l=0 := by
  let A:=a*C.x l-b*C.y l
  let B:=b*C.x l+a*C.y l
  have e₁:A*C.ty l-B*C.tx l=0 := by
    have eq:=(law l).symm.trans fl
    dsimp only [A,B]
    simp only [normalSupport,tangentSupport] at eq
    linear_combination eq
  have e₂:A*C.ty r-B*C.tx r=0 := by
    have eq:=(law r).symm.trans fr
    simp only [normalSupport,tangentSupport,cx,cy] at eq
    dsimp only [A,B]
    linear_combination eq
  have aa:A=0:=by
    apply (mul_eq_zero.mp (show A*(C.tx l*C.ty r-C.ty l*C.tx r)=0 by
      linear_combination C.tx l*e₂-C.tx r*e₁)).resolve_right trans
  have bb:B=0:=by
    apply (mul_eq_zero.mp (show B*(C.tx l*C.ty r-C.ty l*C.tx r)=0 by
      linear_combination C.ty l*e₂-C.ty r*e₁)).resolve_right trans
  have det: a^2+b^2≠0:=(add_pos_of_pos_of_nonneg (sq_pos_of_pos ha) (sq_nonneg b)).ne'
  constructor
  · apply (mul_eq_zero.mp (show C.x l*(a^2+b^2)=0 by dsimp only [A,B] at aa bb;linear_combination a*aa+b*bb)).resolve_right det
  · apply (mul_eq_zero.mp (show C.y l*(a^2+b^2)=0 by dsimp only [A,B] at aa bb;linear_combination a*bb-b*aa)).resolve_right det

theorem positionForce_center_jet {a b:ℝ}
    (law:∀s,C.positionForce s= -a*C.normalSupport s-b*C.tangentSupport s) {s:ℝ}
    (cx:C.x s=0) (cy:C.y s=0) :
    deriv C.positionForce s= -b ∧ deriv (deriv C.positionForce) s=a*C.k s ∧
      deriv (deriv (deriv C.positionForce)) s=2*a*C.v s+b*(C.k s)^2 := by
  let z:=C.centeredSupportProfile law
  have hp:z.p s=0:=by change C.normalSupport s=0;simp [normalSupport,cx,cy]
  have hq:z.q s=0:=by change C.tangentSupport s=0;simp [tangentSupport,cx,cy]
  have eq : C.positionForce=z.force := funext law
  rw [eq]
  exact z.force_center_jet hp hq

/-- A single centered inflection forces a global half turn of the physical
image, for arbitrary angular coefficient. -/
theorem position_center_inflection_halfturn {a b:ℝ}
    (law:∀s,C.positionForce s= -a*C.normalSupport s-b*C.tangentSupport s) {t:ℝ}
    (cx:C.x t=0) (cy:C.y t=0) (hk:C.k t=0) (s:ℝ) :
    C.x (2*t-s)= -C.x s ∧ C.y (2*t-s)= -C.y s := by
  let z:=C.centeredSupportProfile law
  have hp:z.p t=0:=by change C.normalSupport t=0;simp [normalSupport,cx,cy]
  have hq:z.q t=0:=by change C.tangentSupport t=0;simp [tangentSupport,cx,cy]
  let τ:=fun v:ℝ=>2*t-v
  have sym (v:ℝ) : C.k (τ v)= -C.k v := (z.centered_inflection_reflection t hk hp hq v).1
  have dt (v:ℝ) : HasDerivAt τ (-1) v := by convert! (hasDerivAt_id v).const_sub (2*t) using 1
  let X:=fun v=>C.tx (τ v)-C.tx v
  let Y:=fun v=>C.ty (τ v)-C.ty v
  have dx (v:ℝ):HasDerivAt X (-C.k v*Y v) v := by
    apply (((C.dtx (τ v)).comp v (dt v)).sub (C.dtx v)).congr_deriv
    rw [sym];dsimp only [Y];ring
  have dy (v:ℝ):HasDerivAt Y (C.k v*X v) v := by
    apply (((C.dty (τ v)).comp v (dt v)).sub (C.dty v)).congr_deriv
    rw [sym];dsimp only [X];ring
  have der (v:ℝ):HasDerivAt (fun w=>X w^2+Y w^2) 0 v := by
    apply (((dx v).pow 2).add ((dy v).pow 2)).congr_deriv
    ring
  have reflect (v:ℝ) : C.tx (τ v)=C.tx v ∧ C.ty (τ v)=C.ty v := by
    have e:=is_const_of_deriv_eq_zero (fun w=>(der w).differentiableAt) (fun w=>(der w).deriv) v t
    have fix:τ t=t:=by dsimp only [τ];ring
    have sum:X v^2+Y v^2=0:=by simpa only [show X t=0 by simp [X,fix],show Y t=0 by simp [Y,fix],zero_pow (by decide : 2≠0),add_zero] using e
    exact ⟨sub_eq_zero.mp (show X v=0 by nlinarith only [sq_nonneg (Y v),sum]),
      sub_eq_zero.mp (show Y v=0 by nlinarith only [sq_nonneg (X v),sum])⟩
  have coord (f g:ℝ→ℝ) (df:∀v,HasDerivAt f (g v) v) (rg:∀v,g (τ v)=g v) (fx:f t=0) :
      f (τ s)= -f s := by
    have d (v:ℝ) : HasDerivAt (fun w=>f (τ w)+f w) 0 v := by
      apply (((df (τ v)).comp v (dt v)).add (df v)).congr_deriv
      rw [rg];ring
    have e:=is_const_of_deriv_eq_zero (fun w=>(d w).differentiableAt) (fun w=>(d w).deriv) s t
    have fix:τ t=t:=by dsimp only [τ];ring
    change f (τ s)+f s=f (τ t)+f t at e
    rw [fix,fx] at e
    linarith
  exact ⟨coord C.x C.tx C.dx (fun v=>(reflect v).1) cx,coord C.y C.ty C.dy (fun v=>(reflect v).2) cy⟩

end ClosedSimilarity.ClosedUnitFrenetCurve
#print axioms ClosedSimilarity.ClosedUnitFrenetCurve.transverse_force_zero_center
#print axioms ClosedSimilarity.ClosedUnitFrenetCurve.position_center_inflection_halfturn
