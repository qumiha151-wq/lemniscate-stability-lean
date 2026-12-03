import Migration.GeometricForceVariation
import Migration.SublevelMaterialCurve

noncomputable section
open Set MeasureTheory
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false
namespace MigrationGeometry.Flow.PeriodicRegularPosition

/-- Periodic Jacobi integration by parts for an arbitrary smooth scalar on
an actual material curve, by transfer to its arclength parametrization. -/
theorem material_jacobi_pairing (p : PeriodicRegularPosition) {z : ℝ→ℝ}
    (cz : ContDiff ℝ ∞ z) (pz : Function.Periodic z p.period) :
    let γ:=p.position
    let S:=scalarArcJet γ z
    (∫u in (0:ℝ)..p.period,(-z u*normalForceVariation γ z u+
      1/2*curvature γ u*force γ u*z u^2)*speed γ u)=
    ∫u in (0:ℝ)..p.period,NormalJacobi.reducedForm (curvature γ u) (curvatureGradient γ u)
      (z u) (S 1 u) (S 2 u)*speed γ u := by
  let γ:=p.position
  let S:=scalarArcJet γ z
  let Y:=fun n s=> S n (p.arclengthInverse s)
  let k:=curvature γ
  let w:=curvatureGradient γ
  let q:=curvatureSecond γ
  let A:=fun u=>NormalJacobi.pairing (k u) (w u) (q u) (z u) (S 1 u) (S 2 u) (S 4 u)
  let B:=fun u=>NormalJacobi.reducedForm (k u) (w u) (z u) (S 1 u) (S 2 u)
  have ss (n : ℕ) : ContDiff ℝ ∞ (S n):=scalarArcJet_smooth p.smooth p.regular cz n
  have ds (n : ℕ) (s : ℝ) : HasDerivAt (Y n) (Y (n+1) s) s := by
    apply ((scalarArcJet_hasDerivAt p.smooth p.regular cz n (p.arclengthInverse s)).comp s
      (p.inverse_hasDerivAt s)).congr_deriv
    change speed γ (p.arclengthInverse s)*S (n+1) (p.arclengthInverse s)*
      (speed γ (p.arclengthInverse s))⁻¹=S (n+1) (p.arclengthInverse s)
    have gp : speed γ (p.arclengthInverse s)≠0:=(speed_pos p.regular _).ne'
    field_simp [gp]
  have ps (n : ℕ) : Function.Periodic (S n) p.period := by
    induction n with
    | zero => exact pz
    | succ n ih => exact arcDerivative_periodic p.smooth p.periodic ((ss n).differentiable (by simp)) ih
  have ends (n : ℕ) : Y n p.length=Y n 0 := by
    simpa only [Y,zero_add] using
      (show S n (p.arclengthInverse (0+p.length))=S n (p.arclengthInverse 0) by
        rw [p.inverse_add_length,ps n])
  let b:=p.bendingCurve
  have bp : b.period=p.length:=rfl
  have id:=NormalJacobi.integrated_reducedForm b.curvature b.curvature₁ b.curvature₂
    (Y 0) (Y 1) (Y 2) (Y 3) (Y 4) p.length b.curvature_deriv b.curvature₁_deriv
    (ds 0) (ds 1) (ds 2) (ds 3) b.curvature₂_continuous
    ((ss 4).continuous.comp p.inverse_continuous)
    (by simpa only [zero_add,bp] using b.curvature_periodic 0)
    (by simpa only [zero_add,bp] using b.curvature₁_periodic 0) (ends 0) (ends 1) (ends 2) (ends 3)
  have sk : Continuous k:=(curvature_smooth p.smooth p.regular).continuous
  have sw : Continuous w:=(curvatureGradient_smooth p.smooth p.regular).continuous
  have sq : Continuous q:=(curvatureSecond_smooth p.smooth p.regular).continuous
  have sz:=cz.continuous
  have j (n : ℕ):=(ss n).continuous
  have ca : Continuous A := by dsimp only [A,NormalJacobi.pairing]; fun_prop
  have cb : Continuous B := by dsimp only [B,NormalJacobi.reducedForm]; fun_prop
  change (∫s in (0:ℝ)..p.length,A (p.arclengthInverse s))=
    ∫s in (0:ℝ)..p.length,B (p.arclengthInverse s) at id
  rw [p.integral_comp_inverse ca,p.integral_comp_inverse cb] at id
  exact id

end MigrationGeometry.Flow.PeriodicRegularPosition
#print axioms MigrationGeometry.Flow.PeriodicRegularPosition.material_jacobi_pairing
