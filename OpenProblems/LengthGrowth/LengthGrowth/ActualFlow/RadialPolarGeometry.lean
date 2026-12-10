import LengthGrowth.ActualFlow.RadialForceFormula

noncomputable section
open scoped ComplexConjugate
open LengthGrowth.ActualFlow
namespace LengthGrowth.RadialWiener

def axis (x:ℝ):ℂ:=Complex.exp ((x:ℂ)*Complex.I)
def polarPosition (r:ℝ→ℝ) (x:ℝ):ℂ:=(r x:ℂ)*axis x
private def first (r p x:ℝ):ℂ:=axis x*((p:ℂ)+(r:ℂ)*Complex.I)
private def second (r p q x:ℝ):ℂ:=axis x*((q:ℂ)-r+(2:ℂ)*p*Complex.I)

theorem axis_norm (x:ℝ):‖axis x‖=1 := by simp [axis,Complex.norm_exp]
private theorem axis_deriv (x:ℝ):HasDerivAt axis (axis x*Complex.I) x := by
  unfold axis
  simpa only [id_eq,one_mul,Complex.ofReal_one] using
    (((hasDerivAt_id x).ofReal_comp.mul_const Complex.I).cexp)

theorem polarPosition_deriv {r:ℝ→ℝ} {p x:ℝ} (dr:HasDerivAt r p x) :
    HasDerivAt (polarPosition r) (first (r x) p x) x := by
  apply (dr.ofReal_comp.mul (axis_deriv x)).congr_deriv
  unfold first
  ring

private theorem first_deriv {r p:ℝ→ℝ} {q x:ℝ} (dr:HasDerivAt r (p x) x) (dp:HasDerivAt p q x) :
    HasDerivAt (fun y=>first (r y) (p y) y) (second (r x) (p x) q x) x := by
  apply ((axis_deriv x).mul (dp.ofReal_comp.add (dr.ofReal_comp.mul_const Complex.I))).congr_deriv
  unfold second
  simp only [Pi.add_apply]
  linear_combination axis x*(r x:ℂ)*Complex.I_sq

theorem polar_speed {r:ℝ→ℝ} {p x:ℝ} (dr:HasDerivAt r p x) :
    speed (polarPosition r) x=Real.sqrt (speedSq (r x) p) := by
  rw [speed,(polarPosition_deriv dr).deriv,first,norm_mul,axis_norm,one_mul,
    Complex.norm_def,Complex.normSq_apply]
  congr 1
  simp [speedSq,pow_two,add_comm]

private theorem det_normalized (v a:ℝ) (V W:ℂ) :
    (conj ((v:ℂ)*V)*((a:ℂ)*V+(v:ℂ)*W)).im=v^2*(conj V*W).im := by
  have eq:conj ((v:ℂ)*V)*((a:ℂ)*V+(v:ℂ)*W)=
      ((v*a*‖V‖^2:ℝ):ℂ)+((v^2:ℝ):ℂ)*(conj V*W) := by
    push_cast
    rw [map_mul,Complex.conj_ofReal,←Complex.conj_mul']
    ring
  rw [eq]
  simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,zero_add,zero_mul,add_zero]

private theorem det_first_second (r p q x:ℝ) :
    (conj (first r p x)*second r p q x).im=curvatureNum r p q := by
  have ee:conj (axis x)*axis x=1:=by rw [Complex.conj_mul',axis_norm];norm_num
  let b:ℂ:=(p:ℂ)+(r:ℂ)*Complex.I
  let c:ℂ:=(q:ℂ)-r+2*p*Complex.I
  have same:conj (first r p x)*second r p q x=conj b*c:=by
    change conj (axis x*b)*(axis x*c)=_
    rw [map_mul,show conj (axis x)*conj b*(axis x*c)=(conj (axis x)*axis x)*(conj b*c) by ring,ee,one_mul]
  rw [same]
  simp [b,c,curvatureNum,Complex.mul_im]
  ring

theorem polar_curvature (r p q:ℝ→ℝ) (pos:∀x,0<r x)
    (dr:∀x,HasDerivAt r (p x) x) (dp:∀x,HasDerivAt p (q x) x) :
    curvature (polarPosition r)=polarCurvature r p q := by
  let v:=inverseSpeed r p
  let V:=fun y=>first (r y) (p y) y
  have tan : tangent (polarPosition r)=(fun y=>(v y:ℂ)*V y) := by
    funext y
    rw [tangent,arcDerivative,polar_speed (dr y),(polarPosition_deriv (dr y)).deriv,Complex.real_smul]
    rfl
  funext x
  let va:=-(speedSq₁ (r x) (p x) (q x))/2*v x^3
  have dv:HasDerivAt v va x:=inverseSpeed_hasDerivAt (pos x) (dr x) (dp x)
  have dt:HasDerivAt (tangent (polarPosition r)) ((va:ℂ)*V x+(v x:ℂ)*second (r x) (p x) (q x) x) x:=by
    rw [tan]
    exact dv.ofReal_comp.mul (first_deriv (dr x) (dp x))
  rw [curvature,dt.deriv,tan,polar_speed (dr x)]
  change (conj ((v x:ℂ)*V x)*((va:ℂ)*V x+(v x:ℂ)*second (r x) (p x) (q x) x)).im/_=_
  rw [det_normalized,det_first_second]
  unfold polarCurvature
  dsimp [v,inverseSpeed]
  ring

/-- The intrinsic curvature force of the actual complex position, projected
onto the radial graph and normalized by the expanding reference radius. -/
theorem polar_actual_force (r p q c d:ℝ→ℝ) (pos:∀x,0<r x)
    (dr:∀x,HasDerivAt r (p x) x) (dp:∀x,HasDerivAt p (q x) x)
    (dq:∀x,HasDerivAt q (c x) x) (dc:∀x,HasDerivAt c (d x) x) (x:ℝ) :
    force (polarPosition r) x/(r x*inverseSpeed r p x)-r x/2=
      radialRhs (r x-1) (p x) (q x) (c x) (d x) := by
  have arc (f:ℝ→ℝ):arcDerivative (polarPosition r) f=arclengthD r p f := by
    funext y
    rw [arcDerivative,polar_speed (dr y),smul_eq_mul]
    rfl
  rw [force,curvatureSecond,curvatureGradient,polar_curvature r p q pos dr dp,arc,arc]
  exact radial_force_formula r p q c d pos dr dp dq dc x

end LengthGrowth.RadialWiener
#print axioms LengthGrowth.RadialWiener.polar_actual_force
