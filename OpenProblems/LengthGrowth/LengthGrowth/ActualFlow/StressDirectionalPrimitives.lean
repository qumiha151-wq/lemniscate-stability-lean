import LengthGrowth.ActualFlow.StressPhaseAlignment

noncomputable section
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false
namespace LengthGrowth.StressPhase

def proj (h k p u v:ℝ):=(k^2/2*u+p*v)/amplitude h k p
def crossFlux (h k p:ℝ):=k^5/(amplitude h k p)^2
def crossWork (h k p F:ℝ):=2*(k^5/(amplitude h k p)^3)*(p/amplitude h k p)*F
def crossDefect (h k p:ℝ):=5*k^4*p/(amplitude h k p)^2

theorem numerator_derivative {k p u v:ℝ→ℝ} {s F:ℝ} (dk:HasDerivAt k (p s) s)
    (dp:HasDerivAt p (F-k s^3/2) s) (du:HasDerivAt u (k s*v s) s) (dv:HasDerivAt v (-k s*u s) s) :
    HasDerivAt (fun x=>k x^2/2*u x+p x*v x) (F*v s) s := by
  apply ((((dk.pow 2).div_const 2).mul du).add (dp.mul dv)).congr_deriv
  change 2*k s^1*p s/2*u s+k s^2/2*(k s*v s)+((F-k s^3/2)*v s+p s*(-k s*u s))=_
  ring

theorem proj_derivative {h:ℝ} (hh:0<h) {k p u v:ℝ→ℝ} {s F:ℝ} (dk:HasDerivAt k (p s) s)
    (dp:HasDerivAt p (F-k s^3/2) s) (du:HasDerivAt u (k s*v s) s) (dv:HasDerivAt v (-k s*u s) s) :
    HasDerivAt (fun x=>proj h (k x) (p x) (u x) (v x))
      ((v s-proj h (k s) (p s) (u s) (v s)*(p s/amplitude h (k s) (p s)))*F/amplitude h (k s) (p s)) s := by
  apply ((numerator_derivative dk dp du dv).div (amplitude_derivative hh dk dp) (amplitude_pos hh _ _).ne').congr_deriv
  let a:=amplitude h (k s) (p s)
  change (F*v s*a-(k s^2/2*u s+p s*v s)*(p s*F/a))/a^2=
    (v s-(k s^2/2*u s+p s*v s)/a*(p s/a))*F/a
  field_simp [(show 0<a from amplitude_pos hh _ _).ne']

theorem cross_derivative {h:ℝ} (hh:0<h) {k p:ℝ→ℝ} {u F:ℝ}
    (dk:HasDerivAt k (p u) u) (dp:HasDerivAt p (F-k u^3/2) u):
    HasDerivAt (fun x=>crossFlux h (k x) (p x)) (crossDefect h (k u) (p u)-crossWork h (k u) (p u) F) u := by
  let a:=amplitude h (k u) (p u)
  have za:0<a:=amplitude_pos hh _ _
  apply ((dk.pow 5).div ((amplitude_derivative hh dk dp).pow 2) (pow_ne_zero 2 za.ne')).congr_deriv
  change ((5*k u^4*p u)*a^2-k u^5*(2*a^1*(p u*F/a)))/(a^2)^2=
    5*k u^4*p u/a^2-2*(k u^5/a^3)*(p u/a)*F
  field_simp [za.ne']

theorem projection_algebra {a k p u v h:ℝ} (za:0<a) (law:a^2=h^4+k^4/4+p^2)
    (unit:u^2+v^2=1) :
    let c:=k^2/(2*a)
    let b:=p/a
    let A:=c*u+b*v
    let B:=c*v-b*u
    let r:=1-h^4/a^2
    A^2+B^2=r ∧ c*A-b*B=r*u ∧
    k^2*(5*(r*u)^2-3*A^2-2*B^2)=
      k^2*(5*c^2-3)*(A^2-B^2)-5*k^4*p/a^2*A*B-5*k^2*h^4/a^2*B^2 := by
  dsimp only
  have circle:(k^2/(2*a))^2+(p/a)^2=1-h^4/a^2 := by
    field_simp [za.ne']
    linarith only [law]
  constructor
  · calc
      _=((k^2/(2*a))^2+(p/a)^2)*(u^2+v^2):=by ring
      _=_:=by rw [circle,unit,mul_one]
  have basis:k^2/(2*a)*(k^2/(2*a)*u+p/a*v)-p/a*(k^2/(2*a)*v-p/a*u)=(1-h^4/a^2)*u:=by
    rw [←circle];ring
  refine ⟨basis,?_⟩
  rw [←basis]
  linear_combination (norm:=ring_nf) 5*k^2*(k^2/(2*a)*v-p/a*u)^2*circle

end LengthGrowth.StressPhase
#print axioms LengthGrowth.StressPhase.projection_algebra
