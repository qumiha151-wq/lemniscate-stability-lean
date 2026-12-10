import Migration.RestartGaugeMean

noncomputable section
open Set
namespace MigrationGeometry.RestartDuhamel.NativeGauge
open Flow RestartTube GeometricRate
variable {J:Set ℝ} (D:SmoothPeriodicImmersion J)

private theorem jet_step {f:ℝ→ℝ} (smooth:ContDiff ℝ 4 f) (m:ℕ) (hm:m<4) (s:ℝ) :
    HasDerivAt (iteratedDeriv m f) (iteratedDeriv (m+1) f s) s := by
  rw [iteratedDeriv_succ]
  exact (smooth.differentiable_iteratedDeriv m (by exact_mod_cast hm) s).hasDerivAt

theorem lifted_slice (uniform:Uniform D) {t:ℝ} (ht:t∈J) (f:ℝ→ℝ)
    (smooth:ContDiff ℝ 4 f) (lift:∀s,tangent (D.position t) s=direction (f s)) :
    AngularSlice (D.position t) (tangent (D.position t)) (iteratedDeriv 1 f) (iteratedDeriv 2 f)
      (radius D t) := by
  refine ⟨radius_pos D ht,?_,tangent_unit (D.immersion _ ht),?_,jet_step smooth 1 (by decide)⟩
  · intro s
    simpa only [Complex.real_smul,uniform t ht] using
      (position_hasDerivAt (D.position_slice_smooth ht) (D.immersion t ht) s).deriv
  · intro s
    rw [show tangent (D.position t)=(fun y=>direction (f y)) from funext lift]
    have d:HasDerivAt f (iteratedDeriv 1 f s) s := by
      simpa only [iteratedDeriv_zero] using jet_step smooth 0 (by decide) s
    exact ((d.ofReal_comp.mul_const Complex.I).cexp).congr_deriv (by unfold direction;ring)

theorem lifted_jets (uniform:Uniform D) {t:ℝ} (ht:t∈J) (f:ℝ→ℝ)
    (smooth:ContDiff ℝ 4 f) (lift:∀s,tangent (D.position t) s=direction (f s)) :
    turn D t=iteratedDeriv 1 f ∧ bend D t=iteratedDeriv 2 f := by
  let A:=lifted_slice D uniform ht f smooth lift
  have rp:radius D t ≠ 0 := (radius_pos D ht).ne'
  constructor <;> funext s
  · rw [turn,(A.components s).1];field_simp
  · rw [bend,(A.components s).2];field_simp

/-- The actual tangential frame velocity fixes the native angular evolution.
Its primitive P below is defined directly from the flow; no gauge equality is supplied. -/
theorem native_angle (flow:D.HasElasticNormalVelocity) (uniform:Uniform D)
    (θ:ℝ→ℝ→ℝ) (lift:∀r∈J,∀s,tangent (D.position r) s=direction (θ r s))
    {τ:ℝ} {clock:ℝ→ℝ} (ht:clock τ∈J) (s:ℝ)
    (smooth:ContDiff ℝ 4 (θ (clock τ))) (age:DifferentiableAt ℝ (fun r=>θ r s) (clock τ))
    (clockRate:HasDerivAt clock ((radius D (clock τ))^4) τ) :
    HasDerivAt (fun r=>θ (clock r) s)
      (-iteratedDeriv 4 (θ (clock τ)) s-(5/2)*(iteratedDeriv 1 (θ (clock τ)) s)^2*
        iteratedDeriv 2 (θ (clock τ)) s+iteratedDeriv 1 (θ (clock τ)) s*primitive D (clock τ) s) τ := by
  let t:=clock τ
  have k:=lifted_jets D uniform ht (θ t) smooth (lift _ ht)
  have A:=lifted_slice D uniform ht (θ t) smooth (lift _ ht)
  apply native_angle_rate D flow lift ht s age A (jet_step smooth 2 (by decide)) (jet_step smooth 3 (by decide)) clockRate
  change D.frameTangential t s=(primitive D t s-iteratedDeriv 1 (θ t) s*iteratedDeriv 2 (θ t) s)/(radius D t)^3
  rw [primitive,k.1,k.2,add_sub_cancel_right,drift]
  exact (eq_div_iff (pow_ne_zero 3 (radius_pos D ht).ne')).mpr (mul_comm ..)

theorem lifted_primitive_deriv (flow:D.HasElasticNormalVelocity) (uniform:Uniform D)
    {t:ℝ} (ht:t∈J) (f:ℝ→ℝ) (smooth:ContDiff ℝ 4 f)
    (lift:∀s,tangent (D.position t) s=direction (f s)) (s:ℝ) :
    let H:=fun y=>(iteratedDeriv 2 f y)^2-(iteratedDeriv 1 f y)^4/2
    HasDerivAt (primitive D t) (H s-mean D H) s := by
  obtain ⟨v,w⟩:=lifted_jets D uniform ht f smooth lift
  have eqH : stressDensity D t=(fun y=>(iteratedDeriv 2 f y)^2-(iteratedDeriv 1 f y)^4/2) := by
    funext y;rw [stressDensity,v,w]
  simpa only [eqH] using primitive_deriv D flow uniform ht s

end MigrationGeometry.RestartDuhamel.NativeGauge
#print axioms MigrationGeometry.RestartDuhamel.NativeGauge.native_angle
