import Migration.GaugedMaterialJacobi

noncomputable section
open Set
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false
namespace MigrationGeometry.Flow

/-- Iterated derivatives in the actual angular material coordinate. -/
def angularJet (f : ℝ→ℝ) : ℕ→ℝ→ℝ
  | 0=>f
  | n+1=>deriv (angularJet f n)

theorem angularJet_uniform {γ : ℝ→ℂ} {f : ℝ→ℝ} (sm : ContDiff ℝ ∞ γ)
    (reg : ∀x,deriv γ x≠0) (sf : ContDiff ℝ ∞ f) {R : ℝ} (uniform : ∀u,speed γ u=R)
    (n : ℕ) : angularJet f n=fun u=>R^n*scalarArcJet γ f n u := by
  induction n with
  | zero=>funext u; simp [angularJet,scalarArcJet]
  | succ n ih=>
    funext u
    change deriv (angularJet f n) u=R^(n+1)*scalarArcJet γ f (n+1) u
    rw [ih,((scalarArcJet_hasDerivAt sm reg sf n u).const_mul (R^n)).deriv,uniform,pow_succ]
    ring

namespace SmoothPeriodicImmersion
variable {I J : Set ℝ}

/-- In a uniform angular coordinate and a member's own fourth-order clock,
the physical variation obeys the stated biharmonic heat equation. The
fixed-physical-time launch derivative is taken before this change of clock. -/
theorem angular_heat_hasDerivAt (B : ℝ→SmoothPeriodicImmersion J) (oi : IsOpen I)
    (smooth : SmoothLaunchFamily I B) (flow : ∀a∈I,(B a).HasElasticNormalVelocity)
    {r : ℝ} (hr : r∈I) (ψ : ℝ→ℝ) {τ R : ℝ} (ht : ψ τ∈J) (clock : HasDerivAt ψ (R^4) τ)
    (uniform : ∀x,speed ((B r).position (ψ τ)) x=R)
    {P : ℝ} (pos : 0<P) (period : ∀a∈I,Function.Periodic ((B a).position (ψ τ)) P) (u : ℝ) :
    let t:=ψ τ
    let z:=launchNormal B r t
    let S:=angularJet z
    let v:=fun x=>R*curvature ((B r).position t) x
    let w:=deriv v u
    let j:=deriv (deriv v) u
    let U:=R^3*(B r).frameTangential t u
    HasDerivAt (fun η=>launchNormal B r (ψ η) u)
      (-S 4 u-(5/2)*(v u)^2*S 2 u+(U-5*v u*w)*S 1 u-
        (3*w^2+4*v u*j+(3/2)*(v u)^4)*z u) τ := by
  let t:=ψ τ
  let γ:=(B r).position t
  let z:=launchNormal B r t
  let S:=scalarArcJet γ z
  let k:=curvature γ
  let p:=curvatureGradient γ
  let q:=curvatureSecond γ
  let A:=(B r).frameTangential t u
  let v:=fun x=>R*k x
  let C:=materialLaunchSlice B oi smooth ht pos period
  have sm:= (B r).position_slice_smooth ht
  have reg:=(B r).immersion t ht
  have cz : ContDiff ℝ ∞ z:=C.frameNormal_smooth hr
  have jet (n : ℕ) : angularJet z n u=R^n*S n u:=
    congrFun (angularJet_uniform sm reg cz uniform n) u
  have dv : deriv v=fun x=>R^2*p x := by
    funext x
    have D : HasDerivAt k (speed γ x*p x) x :=
      hasDerivAt_speed_smul_arcDerivative reg ((curvature_smooth sm reg).differentiable (by simp)) x
    have d : HasDerivAt v (R*(speed γ x*p x)) x := D.const_mul R
    rw [d.deriv,uniform]
    ring
  have dd : deriv (deriv v) u=R^3*q u := by
    have D : HasDerivAt p (speed γ u*q u) u :=
      hasDerivAt_speed_smul_arcDerivative reg ((curvatureGradient_smooth sm reg).differentiable (by simp)) u
    rw [dv,(D.const_mul (R^2)).deriv,uniform]
    ring
  have d:=launchNormal_gauged_hasDerivAt B oi smooth flow hr ht pos period u
  apply (d.comp τ clock).congr_deriv
  change (-(S 4 u+(5/2)*k u^2*S 2 u+5*k u*p u*S 1 u+
      (3*p u^2+4*k u*q u+(3/2)*k u^4)*z u)+A*S 1 u)*R^4=
    -(angularJet z 4 u)-(5/2)*(v u)^2*angularJet z 2 u+
      (R^3*A-5*v u*deriv v u)*angularJet z 1 u-
      (3*(deriv v u)^2+4*v u*deriv (deriv v) u+(3/2)*(v u)^4)*z u
  rw [jet 4,jet 2,jet 1,dd,dv]
  dsimp only [v]
  ring

end SmoothPeriodicImmersion
end MigrationGeometry.Flow
#print axioms MigrationGeometry.Flow.SmoothPeriodicImmersion.angular_heat_hasDerivAt
