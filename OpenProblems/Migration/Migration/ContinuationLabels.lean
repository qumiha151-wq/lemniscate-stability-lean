import Migration.QuarterOriginalLabels

/-! A single time-independent relabelling works on every finite horizon. -/

noncomputable section
open Set
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery
open Flow
set_option maxHeartbeats 900000

theorem global_original_labels {γ : ℝ → ℂ} {L : ℝ → ℝ} (onto : Function.Surjective L)
    (sm : ContDiff ℝ ∞ L) (pos : ∀ s, 0 < deriv L s)
    (shift : ∀ s, L (s+PhysicalModes.period) = L s + PhysicalModes.period)
    {X : ℝ → ℝ → ℂ} {A : ℝ → ℝ → ℝ}
    (motion : ∀ H : ℝ, 0 < H → ElasticSlab (γ ∘ L) H X A) :
    ∃ (Z : ℝ → ℝ → ℂ) (B : ℝ → ℝ → ℝ),
      (∀ H : ℝ, 0 < H → ElasticSlab γ H Z B) ∧ ∀ t, Z t ∘ L = X t := by
  let E := ((strictMono_of_deriv_pos pos).orderIsoOfSurjective L onto).toHomeomorph
  let q : ℝ → ℝ := E.symm
  have dq : ContDiff ℝ ∞ q := E.contDiff_symm_deriv (fun s => (pos s).ne')
    (fun s => (sm.differentiable (by simp) s).hasDerivAt) sm
  have inv (u : ℝ) : L (q u) = u := E.apply_symm_apply u
  have qp (u : ℝ) : 0 < deriv q u := by
    have der := ((sm.differentiable (by simp) _).hasDerivAt.comp u
      (dq.differentiable (by simp) u).hasDerivAt).deriv
    have idEq : L ∘ q = id := funext inv
    rw [idEq,deriv_id] at der
    by_contra! n
    have np := mul_nonpos_of_nonneg_of_nonpos (pos (q u)).le n
    linarith
  refine ⟨fun t => X t ∘ q, fun t u => A t (q u), ?_, ?_⟩
  · intro H hH
    obtain ⟨Z,B,⟨h,start,cont,space,_⟩,eq⟩ :=
      slab_original_labels onto sm pos shift (motion H hH)
    have hz : (fun t => X t ∘ q) = Z := by
      funext t u
      simp only [Function.comp_apply,←eq t,inv]
    refine ⟨h,?_,?_,?_,?_⟩
    · rw [hz]
      exact start
    · rw [hz]
      exact cont
    · rw [hz]
      exact space
    · intro t ht u
      obtain ⟨_,_,_,sp,law⟩ := motion H hH
      obtain ⟨_,sx,reg⟩ := sp t (Ioo_subset_Icc_self ht)
      obtain ⟨T,N,F⟩ := finite_relabel_force sx reg (dq.differentiable (by simp)) qp
      simpa only [Function.comp_apply,T,N,F] using law t ht (q u)
  · intro t
    funext x
    exact congrArg (X t) ((strictMono_of_deriv_pos pos).injective (inv (L x)))

end MigrationGeometry.RestartDuhamel.AngleRecovery
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.global_original_labels
