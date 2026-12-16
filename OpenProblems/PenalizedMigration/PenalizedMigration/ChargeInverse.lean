import PenalizedMigration.ChargeJacobian

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.Charge
open PhysicalModes AngularReality AngleRecovery
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

variable {h : ℝ} {F : State h → State h}

/-- On the segment between two candidates a single exponential weight
makes the integrated nonlinear term contractive along that segment. -/
theorem Instant.injective (loc : Instant F) (hh : 0<h) (sm : ContDiff ℝ ∞ F) :
    Function.Injective (residual hh F) := by
  intro x y he
  let v := y-x
  let z := fun t : ℝ => x+t • v
  have z0 : z 0 = x := by simp [z]
  have z1 : z 1 = y := by simp [z,v]
  have cz : Continuous z := by unfold z;fun_prop
  have cd : Continuous (fun t => ‖fderiv ℝ F (z t)‖) :=
    ((sm.continuous_fderiv (by simp)).comp cz).norm
  obtain ⟨M,b⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn cd.continuousOn
  let c := max 1 (4*M)
  have hc : 1≤c := le_max_left _ _
  let W := scale (h:=h) (-(c^2))
  let U := W.comp (integrate hh)
  have dz (t : ℝ) : HasDerivAt z v t := by
    simpa only [z,one_smul,id_eq] using (((hasDerivAt_id t).smul_const v).const_add x)
  have d (t : ℝ) : HasDerivAt (fun r => U (F (z r))) (U (fderiv ℝ F (z t) v)) t :=
    U.hasFDerivAt.comp_hasDerivAt _ (((sm.differentiable (by simp) (z t)).hasFDerivAt).comp_hasDerivAt t (dz t))
  have step : ‖U (F (z 1))-U (F (z 0))‖ ≤ (1/2)*‖W v‖ := by
    refine norm_image_sub_le_of_norm_deriv_le_segment_01'
      (f:=fun t => U (F (z t))) (f':=fun t => U (fderiv ℝ F (z t) v))
      (fun t _ => (d t).hasDerivWithinAt) ?_
    intro t ht
    refine loc.bound hh (sm.differentiable (by simp) (z t)) hc ?_ v
    have bt : ‖fderiv ℝ F (z t)‖ ≤ M := (le_abs_self _).trans (b t (Ico_subset_Icc_self ht))
    exact (mul_le_mul_of_nonneg_left bt (by norm_num : (0:ℝ)≤4)).trans (le_max_right _ _)
  have same : integrate hh (F y) - integrate hh (F x) = v := by
    unfold residual at he
    dsimp only [v]
    linear_combination (norm := abel) he
  rw [z1,z0] at step
  change ‖W (integrate hh (F y))-W (integrate hh (F x))‖ ≤ _ at step
  rw [←map_sub,same] at step
  have zero : W v = 0 := norm_le_zero_iff.mp (by linarith only [step])
  have back := congrArg (scale (c^2)) zero
  change scale (c^2) (scale (-(c^2)) (y-x)) = _ at back
  rw [cancel_scale,map_zero] at back
  exact (sub_eq_zero.mp back).symm

/-- The reachable forcing data form an open set in path space, and the
inverse is smooth on that whole set. -/
theorem Instant.inverse (loc : Instant F) (hh : 0<h) (sm : ContDiff ℝ ∞ F) (x : State h) :
    ContDiffAt ℝ ∞ (Function.invFun (residual hh F)) (residual hh F x) ∧
      ∀ᶠ y in 𝓝 (residual hh F x), residual hh F (Function.invFun (residual hh F) y) = y := by
  have sr : ContDiffAt ℝ ∞ (residual hh F) x :=
    (contDiff_id.sub ((integrate hh).contDiff.comp sm)).contDiffAt
  obtain ⟨e,d⟩ := loc.jacobian hh x (sm.differentiable (by simp) x)
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hs := sr.hasStrictFDerivAt' d hn
  have eq : Function.invFun (residual hh F) =ᶠ[𝓝 (residual hh F x)] sr.localInverse d hn :=
    hs.localInverse_unique (Eventually.of_forall (Function.leftInverse_invFun (loc.injective hh sm)))
  refine ⟨(sr.to_localInverse d hn).congr_of_eventuallyEq eq,?_⟩
  filter_upwards [eq,hs.eventually_right_inverse] with y ey hy
  rw [ey]
  exact hy

end MigrationGeometry.RestartDuhamel.Charge
#print axioms MigrationGeometry.RestartDuhamel.Charge.Instant.injective
#print axioms MigrationGeometry.RestartDuhamel.Charge.Instant.inverse
