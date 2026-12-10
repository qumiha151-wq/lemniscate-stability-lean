import SolitonClassification.DoubleForceCenter
import SolitonClassification.ForceSignPassage
import SolitonClassification.NashCircleGenerators

noncomputable section
namespace ClosedSimilarity.ClosedUnitFrenetCurve
variable (C:ClosedUnitFrenetCurve)

/-- Opposite force passages at a transverse double visit force a pure
expander, two simple centered curvature inflections and a global half turn. -/
theorem opposite_force_passages {a b:ℝ} (ha:0<a)
    (law:∀s,C.positionForce s= -a*C.normalSupport s-b*C.tangentSupport s) {l r:ℝ}
    (cx:C.x r=C.x l) (cy:C.y r=C.y l) (trans:C.tx l*C.ty r-C.ty l*C.tx r≠0)
    (up:PositivePassage C.positionForce l) (down:NegativePassage C.positionForce r) :
    b=0 ∧ C.x l=0 ∧ C.y l=0 ∧ C.k l=0 ∧ C.k r=0 ∧ C.v l≠0 ∧ C.v r≠0 ∧
      deriv (deriv (deriv C.positionForce)) l=2*a*C.v l ∧
      deriv (deriv (deriv C.positionForce)) r=2*a*C.v r ∧
      (∀s,C.x (2*l-s)= -C.x s ∧ C.y (2*l-s)= -C.y s) ∧
      (∀s,C.x (2*r-s)= -C.x s ∧ C.y (2*r-s)= -C.y s) := by
  obtain ⟨xl,yl⟩:=C.transverse_force_zero_center ha law cx cy trans up.1 down.1
  have xr:=cx.trans xl
  have yr:=cy.trans yl
  have j₁:=C.positionForce_center_jet law xl yl
  have j₂:=C.positionForce_center_jet law xr yr
  have z:b=0:=by linarith only [j₁.1,j₂.1,up.deriv_nonneg,down.deriv_nonpos]
  subst b
  have cf:Continuous C.positionForce:=C.positionForce_eq.symm ▸ C.continuous_force
  have d₁:=up.second_zero (by simpa using j₁.1) cf.continuousAt
  have d₂:=down.second_zero (by simpa using j₂.1) cf.continuousAt
  have k₁:C.k l=0:= (mul_eq_zero.mp (j₁.2.1.symm.trans d₁)).resolve_left ha.ne'
  have k₂:C.k r=0:= (mul_eq_zero.mp (j₂.2.1.symm.trans d₂)).resolve_left ha.ne'
  let u:=C.centeredSupportProfile law
  have simple (s:ℝ) (x:C.x s=0) (y:C.y s=0) (k:C.k s=0) : C.v s≠0 := by
    apply u.centered_pure_inflection_simple C.period_pos k
    · change C.normalSupport s=0;simp [normalSupport,x,y]
    · change C.tangentSupport s=0;simp [tangentSupport,x,y]
  exact ⟨rfl,xl,yl,k₁,k₂,simple _ xl yl k₁,simple _ xr yr k₂,by simpa using j₁.2.2,
    by simpa using j₂.2.2,C.position_center_inflection_halfturn law xl yl k₁,
    C.position_center_inflection_halfturn law xr yr k₂⟩

theorem opposite_force_physical_symmetry {a b x₀ y₀:ℝ} (ha:0<a)
    (shape:∀s,C.positionForce s= -a*(-(C.x s-x₀)*C.ty s+(C.y s-y₀)*C.tx s)-
      b*((C.x s-x₀)*C.tx s+(C.y s-y₀)*C.ty s)) {l r:ℝ}
    (cx:C.x r=C.x l) (cy:C.y r=C.y l) (trans:C.tx l*C.ty r-C.ty l*C.tx r≠0)
    (up:PositivePassage C.positionForce l) (down:NegativePassage C.positionForce r) :
    b=0 ∧ C.x l=x₀ ∧ C.y l=y₀ ∧ C.k l=0 ∧ C.k r=0 ∧ C.v l≠0 ∧ C.v r≠0 ∧
      ∀s, C.x (2*l-s)=2*x₀-C.x s ∧ C.y (2*l-s)=2*y₀-C.y s := by
  let u:=C.lowBendingRecenter x₀ y₀
  have ef:u.positionForce=C.positionForce:=by rw [u.positionForce_eq,C.positionForce_eq];rfl
  have law:∀s,u.positionForce s= -a*u.normalSupport s-b*u.tangentSupport s:=by
    intro s;rw [ef];exact shape s
  have ux:u.x r=u.x l := congrArg (·-x₀) cx
  have uy:u.y r=u.y l := congrArg (·-y₀) cy
  obtain ⟨b0,x,y,k₁,k₂,v₁,v₂,_,_,sym,_⟩:=u.opposite_force_passages ha law ux uy trans (ef ▸ up) (ef ▸ down)
  refine ⟨b0,sub_eq_zero.mp x,sub_eq_zero.mp y,k₁,k₂,v₁,v₂,?_⟩
  intro s
  have ⟨xx,yy⟩:=sym s
  change C.x (2*l-s)-x₀= -(C.x s-x₀) at xx
  change C.y (2*l-s)-y₀= -(C.y s-y₀) at yy
  constructor <;> linarith

end ClosedSimilarity.ClosedUnitFrenetCurve
#print axioms ClosedSimilarity.ClosedUnitFrenetCurve.opposite_force_physical_symmetry
