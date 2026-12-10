import LengthGrowth.ActualFlow.RadialJetPolynomial

noncomputable section
open LengthGrowth.ActualFlow
namespace LengthGrowth.RadialWiener

def inverseSpeed (r p:ℝ→ℝ) (x:ℝ):=(Real.sqrt (speedSq (r x) (p x)))⁻¹
def polarCurvature (r p q:ℝ→ℝ) (x:ℝ):=curvatureNum (r x) (p x) (q x)*inverseSpeed r p x^3
def arclengthD (r p f:ℝ→ℝ) (x:ℝ):=inverseSpeed r p x*deriv f x

private theorem speedSq_positive {r:ℝ} (hr:0<r) (p:ℝ) : 0<speedSq r p := by unfold speedSq;positivity

theorem inverseSpeed_hasDerivAt {r p:ℝ→ℝ} {q x:ℝ} (positive:0<r x)
    (d₀:HasDerivAt r (p x) x) (d₁:HasDerivAt p q x) :
    HasDerivAt (inverseSpeed r p) (-(speedSq₁ (r x) (p x) q)/2*inverseSpeed r p x^3) x := by
  have dw:HasDerivAt (fun y=>speedSq (r y) (p y)) (speedSq₁ (r x) (p x) q) x :=
    ((d₀.pow 2).add (d₁.pow 2)).congr_deriv (by unfold speedSq₁;ring)
  have pw:=speedSq_positive positive (p x)
  apply ((dw.sqrt pw.ne').inv (Real.sqrt_pos.mpr pw).ne').congr_deriv
  unfold inverseSpeed
  field_simp

/-- Two arclength derivatives of the polar curvature produce the rational
radial flow operator, with all four derivatives taken in the polar angle. -/
theorem radial_force_formula (r p q c d:ℝ→ℝ) (positive:∀x,0<r x)
    (dr:∀x,HasDerivAt r (p x) x) (dp:∀x,HasDerivAt p (q x) x)
    (dq:∀x,HasDerivAt q (c x) x) (dc:∀x,HasDerivAt c (d x) x) (x:ℝ) :
    (arclengthD r p (arclengthD r p (polarCurvature r p q)) x+(polarCurvature r p q x)^3/2)/
      (r x*inverseSpeed r p x)-r x/2=radialRhs (r x-1) (p x) (q x) (c x) (d x) := by
  let A:=fun y=>curvatureNum (r y) (p y) (q y)
  let A₁:=fun y=>curvatureNum₁ (r y) (p y) (q y) (c y)
  let A₂:=fun y=>curvatureNum₂ (r y) (p y) (q y) (c y) (d y)
  let W₁:=fun y=>speedSq₁ (r y) (p y) (q y)
  let W₂:=fun y=>speedSq₂ (r y) (p y) (q y) (c y)
  let v:=inverseSpeed r p
  have da (y:ℝ):HasDerivAt A (A₁ y) y := by
    apply ((((dr y).pow 2).add (((dp y).pow 2).const_mul 2)).sub ((dr y).mul (dq y))).congr_deriv
    dsimp [A₁,curvatureNum₁]
    ring
  have da₁(y:ℝ):HasDerivAt A₁ (A₂ y) y := by
    apply (((((dr y).const_mul 2).mul (dp y)).add (((dp y).const_mul 3).mul (dq y))).sub
      ((dr y).mul (dc y))).congr_deriv
    dsimp [A₂,curvatureNum₂]
    ring
  have dw₁(y:ℝ):HasDerivAt W₁ (W₂ y) y := by
    apply ((((dr y).const_mul 2).mul (dp y)).add (((dp y).const_mul 2).mul (dq y))).congr_deriv
    dsimp [W₂,speedSq₂]
    ring
  have dv (y:ℝ):HasDerivAt v (-W₁ y/2*v y^3) y:=inverseSpeed_hasDerivAt (positive y) (dr y) (dp y)
  have dk (y:ℝ):HasDerivAt (polarCurvature r p q) (A₁ y*v y^3-(3/2)*A y*W₁ y*v y^5) y := by
    apply ((da y).mul ((dv y).pow 3)).congr_deriv
    simp only [Pi.pow_apply]
    ring
  have ks : arclengthD r p (polarCurvature r p q)=(fun y=>A₁ y*v y^4-(3/2)*A y*W₁ y*v y^6) := by
    funext y
    change v y*deriv (polarCurvature r p q) y=_
    rw [(dk y).deriv]
    ring
  have dks:HasDerivAt (fun y=>A₁ y*v y^4-(3/2)*A y*W₁ y*v y^6)
      (A₂ x*v x^4-(7/2)*W₁ x*A₁ x*v x^6-(3/2)*A x*W₂ x*v x^6+
        (9/2)*A x*W₁ x^2*v x^8) x := by
    apply (((da₁ x).mul ((dv x).pow 4)).sub (((((da x).const_mul (3/2)).mul
      (dw₁ x))).mul ((dv x).pow 6))).congr_deriv
    simp only [Pi.pow_apply,Pi.mul_apply]
    ring
  rw [ks]
  unfold arclengthD
  rw [dks.deriv]
  change (v x*_+(A x*v x^3)^3/2)/(r x*v x)-r x/2=_
  have pw:=speedSq_positive (positive x) (p x)
  have vn:v x≠0:=inv_ne_zero (Real.sqrt_pos.mpr pw).ne'
  have rel:(v x)^2=(speedSq (r x) (p x))⁻¹:=by
    dsimp [v,inverseSpeed]
    rw [inv_pow,Real.sq_sqrt pw.le]
  have cancel (a b:ℝ): (v x*a+(b*v x^3)^3/2)/(r x*v x)=(a+b^3*v x^8/2)/r x := by
    field_simp
  rw [cancel]
  unfold radialRhs
  rw [show 1+(r x-1)=r x by ring]
  simp only [show v x^4=(v x^2)^2 by ring,show v x^6=(v x^2)^3 by ring,
    show v x^8=(v x^2)^4 by ring,rel]
  dsimp [A,A₁,A₂,W₁,W₂]
  unfold forceNum
  field_simp [(positive x).ne',pw.ne']

end LengthGrowth.RadialWiener
#print axioms LengthGrowth.RadialWiener.radial_force_formula
