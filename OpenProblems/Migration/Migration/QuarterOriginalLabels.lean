import Migration.ReferenceOriginalMotion

/-! Return to the original labels on the very same time interval.
The transported solution still determines the uniform-label solution. -/

noncomputable section
open Set
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery
open Flow
set_option maxHeartbeats 900000

theorem slab_original_labels {γ : ℝ → ℂ} {L : ℝ → ℝ} (onto : Function.Surjective L)
    (sm : ContDiff ℝ ∞ L) (pos : ∀s,0<deriv L s)
    (shift : ∀s,L (s+PhysicalModes.period)=L s+PhysicalModes.period)

    {H : ℝ} {X : ℝ → ℝ → ℂ} {A : ℝ → ℝ → ℝ} (motion : ElasticSlab (γ ∘ L) H X A) :
    ∃ (Z : ℝ → ℝ → ℂ) (B : ℝ → ℝ → ℝ), ElasticSlab γ H Z B ∧ ∀ t, Z t ∘ L = X t := by
  let E := ((strictMono_of_deriv_pos pos).orderIsoOfSurjective L onto).toHomeomorph
  let q : ℝ → ℝ := E.symm
  have dq : ContDiff ℝ ∞ q := E.contDiff_symm_deriv (fun s => (pos s).ne')
    (fun s => (sm.differentiable (by simp) s).hasDerivAt) sm
  have inv (u : ℝ) : L (q u)=u := E.apply_symm_apply u
  have qp (u : ℝ) : 0<deriv q u := by
    have der := ((sm.differentiable (by simp) _).hasDerivAt.comp u
      (dq.differentiable (by simp) u).hasDerivAt).deriv
    have idEq : L ∘ q=id := funext inv
    rw [idEq,deriv_id] at der
    by_contra! n
    have np := mul_nonpos_of_nonneg_of_nonpos (pos (q u)).le n
    linarith
  have degree (u : ℝ) : q (u+PhysicalModes.period)=q u+PhysicalModes.period := by
    apply (strictMono_of_deriv_pos pos).injective
    rw [inv,shift,inv]
  obtain ⟨h,start,cont,space,law⟩ := motion
  refine ⟨fun t => X t ∘ q,fun t u => A t (q u),⟨h,?_,?_,?_,?_⟩,?_⟩
  · funext u
    simp only [start,Function.comp_apply,inv]
  · exact cont.comp (continuous_fst.prodMk (dq.continuous.comp continuous_snd))
  · intro t ht
    obtain ⟨per,sx,reg⟩ := space t ht
    refine ⟨fun u => ?_,sx.comp (dq.of_le (by decide)),?_⟩
    · change X t (q (u+PhysicalModes.period))=X t (q u)
      rw [degree,per]
    · intro u
      have d := ((sx.differentiable (by decide) _).hasDerivAt.scomp u
        (dq.differentiable (by simp) u).hasDerivAt).deriv
      rw [d]
      exact smul_ne_zero (qp u).ne' (reg (q u))
  · intro t ht u
    obtain ⟨_,sx,reg⟩ := space t (Ioo_subset_Icc_self ht)
    obtain ⟨T,N,F⟩ := finite_relabel_force sx reg (dq.differentiable (by simp)) qp
    simpa only [Function.comp_apply,T,N,F] using law t ht (q u)


  · intro t
    funext x
    exact congrArg (X t) ((strictMono_of_deriv_pos pos).injective (inv (L x)))

end MigrationGeometry.RestartDuhamel.AngleRecovery
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.slab_original_labels
