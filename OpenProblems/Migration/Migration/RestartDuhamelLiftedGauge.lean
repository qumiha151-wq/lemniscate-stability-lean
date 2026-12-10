import Migration.RestartDuhamelNative

noncomputable section
open Set
namespace MigrationGeometry.RestartDuhamel.GeometricRate
open Flow RestartTube

theorem native_fourth_angle_rate {J:Set ℝ} (D:SmoothPeriodicImmersion J)
    (flow:D.HasElasticNormalVelocity) {θ:ℝ→ℝ→ℝ}
    (lift:∀r∈J,∀x,tangent (D.position r) x=direction (θ r x))
    {τ:ℝ} {clock:ℝ→ℝ} (ht:clock τ∈J) (x:ℝ)
    (diff:DifferentiableAt ℝ (fun r=>θ r x) (clock τ))
    (smooth:ContDiff ℝ 4 (θ (clock τ))) {ρ primitive:ℝ}
    (uniform:∀s,speed (D.position (clock τ)) s=ρ) (dc:HasDerivAt clock (ρ^4) τ)
    (gauge:D.frameTangential (clock τ) x=
      (primitive-iteratedDeriv 1 (θ (clock τ)) x*iteratedDeriv 2 (θ (clock τ)) x)/ρ^3) :
    HasDerivAt (fun r=>θ (clock r) x)
      (-iteratedDeriv 4 (θ (clock τ)) x -
        (5/2)*(iteratedDeriv 1 (θ (clock τ)) x)^2*iteratedDeriv 2 (θ (clock τ)) x+
        iteratedDeriv 1 (θ (clock τ)) x*primitive) τ := by
  let f:=θ (clock τ)
  let γ:=D.position (clock τ)
  have ds (m:ℕ) (hm:m<4) (s:ℝ) : HasDerivAt (iteratedDeriv m f) (iteratedDeriv (m+1) f s) s := by
    rw [iteratedDeriv_succ]
    exact (smooth.differentiable_iteratedDeriv m (by exact_mod_cast hm) s).hasDerivAt
  have frm : tangent γ=fun s=>direction (f s) := funext (lift _ ht)
  have sl : AngularSlice γ (tangent γ) (iteratedDeriv 1 f) (iteratedDeriv 2 f) ρ := by
    refine ⟨(speed_pos (D.immersion _ ht) x).trans_eq (uniform x),?_,tangent_unit (D.immersion _ ht),?_,ds 1 (by decide)⟩
    · intro s
      simpa only [Complex.real_smul,uniform] using
        (position_hasDerivAt (D.position_slice_smooth ht) (D.immersion _ ht) s).deriv
    · intro s
      rw [frm]
      have d : HasDerivAt f (iteratedDeriv 1 f s) s := by simpa only [iteratedDeriv_zero] using ds 0 (by decide) s
      exact ((d.ofReal_comp.mul_const Complex.I).cexp).congr_deriv (by unfold direction;ring)
  exact native_angle_rate D flow lift ht x diff sl (ds 2 (by decide)) (ds 3 (by decide)) dc gauge

end MigrationGeometry.RestartDuhamel.GeometricRate
#print axioms MigrationGeometry.RestartDuhamel.GeometricRate.native_fourth_angle_rate
