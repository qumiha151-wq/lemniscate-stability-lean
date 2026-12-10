import Migration.PhysicalRelabelForce
import Migration.ReferencePhysicalHeight

noncomputable section
open Set
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery
open Flow

/-- Recover the original material labels by a time-independent inverse. -/
theorem original_from_label {γ : ℝ → ℂ} {L : ℝ → ℝ} (onto : Function.Surjective L)
    (sm : ContDiff ℝ ∞ L) (pos : ∀s,0<deriv L s)
    (shift : ∀s,L (s+PhysicalModes.period)=L s+PhysicalModes.period)
    (motion : LocalElastic (γ ∘ L)) : LocalElastic γ := by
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
  obtain ⟨H,X,A,h,start,cont,space,law⟩ := motion
  refine ⟨H,fun t => X t ∘ q,fun t u => A t (q u),h,?_,?_,?_,?_⟩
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

end MigrationGeometry.RestartDuhamel.AngleRecovery

namespace MigrationGeometry.RestartDuhamel.ExactInitial
open AngleRecovery

/-- The actual stored reference immersion is the initial position at each
original label, and every material point remains above the bound initially. -/
theorem original_elastic_above :
    ∃ (H d : ℝ) (X : ℝ → ℝ → ℂ) (A : ℝ → ℝ → ℝ), ElasticSlab curve H X A ∧
      0<d ∧ d≤H ∧ ∀ t∈Icc 0 d, ∀ s,1/2000<(X t s).im := by
  obtain ⟨L,onto,sm,pos,shift,start⟩ := local_elastic_launch
  obtain ⟨H,X,A,S⟩ := original_from_label onto sm pos shift start
  obtain ⟨d,hd,dh,above⟩ := S.initial_height_window (fun s =>
    lt_of_lt_of_le (show (1:ℝ)/2000<1/1000 by norm_num) (certified_initial_height s))
  exact ⟨H,d,X,A,S,hd,dh,above⟩

end MigrationGeometry.RestartDuhamel.ExactInitial
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.original_elastic_above
