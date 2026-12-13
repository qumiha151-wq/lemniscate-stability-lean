import Migration.PhysicalTimeJacobi
import Migration.ContinuationOrbit

noncomputable section
open Set
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
open Flow PhysicalModes
set_option backward.isDefEq.respectTransparency false

variable {γ : ℝ → ℂ} {X : ℝ → ℝ → ℂ} {A : ℝ → ℝ → ℝ}

/-- The finite slabs supply the spatial conditions at every positive time.
Their velocity identity gives both components in the moving frame. -/
theorem as_immersion_full (motion : ∀ T : ℝ, 0 < T → ElasticSlab γ T X A)
    (sm : ContDiffOn ℝ ∞ (Function.uncurry X) ((Ioi 0 : Set ℝ) ×ˢ univ)) :
    ∃ D : SmoothPeriodicImmersion (Ioi 0), D.position = X ∧ D.period = period ∧
      D.HasElasticNormalVelocity ∧ ∀ t : ℝ, 0 < t → D.frameTangential t = A t := by
  let D : SmoothPeriodicImmersion (Ioi 0) :=
    ⟨isOpen_Ioi,period,period_pos,X,sm,
      fun t ht => ((motion t ht).2.2.2.1 t ⟨le_of_lt ht,le_rfl⟩).1,
      fun t ht => ((motion t ht).2.2.2.1 t ⟨le_of_lt ht,le_rfl⟩).2.2⟩
  have v (t : ℝ) (ht : 0 < t) (u : ℝ) :
      D.velocity t u = A t u • tangent (D.position t) u -
        force (D.position t) u • normal (D.position t) u :=
    ((motion (t+1) (by positivity)).2.2.2.2 t ⟨ht,lt_add_one _⟩ u).deriv
  refine ⟨D,rfl,rfl,?_,?_⟩
  · intro t ht u
    rw [SmoothPeriodicImmersion.frameNormal,v t ht,inner_sub_left,real_inner_smul_left,
      real_inner_smul_left,tangent_normal_orthogonal,real_inner_self_eq_norm_sq,
      normal_unit (D.immersion t ht),one_pow,mul_one,mul_zero,zero_sub]
  · intro t ht
    funext u
    rw [SmoothPeriodicImmersion.frameTangential,v t ht,inner_sub_left,real_inner_smul_left,
      real_inner_smul_left,real_inner_self_eq_norm_sq,tangent_unit (D.immersion t ht),
      real_inner_comm (tangent (D.position t) u),tangent_normal_orthogonal,
      one_pow,mul_one,mul_zero,sub_zero]

theorem as_immersion (motion : ∀ T : ℝ, 0 < T → ElasticSlab γ T X A)
    (sm : ContDiffOn ℝ ∞ (Function.uncurry X) ((Ioi 0 : Set ℝ) ×ˢ univ)) :
    ∃ D : SmoothPeriodicImmersion (Ioi 0), D.position = X ∧ D.period = period ∧
      D.HasElasticNormalVelocity := by
  obtain ⟨D,pos,per,vel,_⟩ := as_immersion_full motion sm
  exact ⟨D,pos,per,vel⟩

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.as_immersion_full
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.as_immersion
