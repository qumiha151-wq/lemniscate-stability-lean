import PenalizedMigration.ChargeProof
import Migration.ContinuationGlobal

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.Charge.Basin
open PhysicalModes AngularReality AngleRecovery Parametric GeometricRate
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

open Flow MaterialGauge

private theorem charged_force {γ : ℝ → ℂ} (s : ContDiff ℝ ∞ γ) (reg : ∀ u, deriv γ u ≠ 0)
    {q : ℝ → ℝ} (sm : ContDiff ℝ ∞ q) (pos : ∀ u, 0 < deriv q u) :
    normal (γ ∘ q) = normal γ ∘ q ∧ force (γ ∘ q) = force γ ∘ q ∧
    curvature (γ ∘ q) = curvature γ ∘ q := by
  have dq := sm.differentiable (by simp)
  obtain ⟨T,N,F⟩ := finite_relabel_force (s.of_le (by decide)) reg dq pos
  refine ⟨N,F,?_⟩
  have rq (u : ℝ) : deriv (γ ∘ q) u ≠ 0 := by
    rw [(((s.differentiable (by simp)) _).hasDerivAt.scomp u (dq u).hasDerivAt).deriv]
    exact smul_ne_zero (pos u).ne' (reg _)
  have arc := relabel_arc (s.differentiable (by simp))
    ((tangent_smooth s reg).differentiable (by simp)) dq pos
  funext u
  rw [curvature_eq_inner_arcDerivative (s.comp sm) rq,T,N,arc]
  exact (curvature_eq_inner_arcDerivative s reg (q u)).symm

theorem relabel {γ : ℝ → ℂ} {lam : ℝ}
    (p : Migrates γ lam) {q : ℝ → ℝ} (sm : ContDiff ℝ ∞ q)
    (pos : ∀ u, 0 < deriv q u) (shift : ∀ u, q (u+period)=q u+period) :
    Migrates (γ ∘ q) lam := by
  obtain ⟨T,h,X,init,reg,slices,bd,law,hi,t,ht,lo⟩ := p
  refine ⟨T,h,fun t => X t ∘ q,congrArg (· ∘ q) init,?_,?_,?_,?_,
    fun x => hi (q x),t,ht,fun x => lo (q x)⟩
  · exact reg.comp (contDiffOn_fst.prodMk (sm.comp_contDiffOn contDiffOn_snd))
      (fun _ hz => ⟨hz.1,mem_univ _⟩)
  · intro s hs
    obtain ⟨per,d,nz⟩ := slices s hs
    refine ⟨fun u => ?_,d.comp sm,?_⟩
    · simp only [Function.comp_apply,shift]
      exact per (q u)
    · intro u
      rw [(((d.differentiable (by simp)) _).hasDerivAt.scomp u
        ((sm.differentiable (by simp)) u).hasDerivAt).deriv]
      exact smul_ne_zero (pos u).ne' (nz _)
  · intro s hs u
    obtain ⟨_,d,nz⟩ := slices s hs
    obtain ⟨N,F,K⟩ := charged_force d nz sm pos
    rw [N,F,K]
    exact bd s hs (q u)
  · intro s hs u
    obtain ⟨_,d,nz⟩ := slices s (Ioo_subset_Icc_self hs)
    obtain ⟨N,F,K⟩ := charged_force d nz sm pos
    rw [N,F,K]
    exact law s hs (q u)

theorem original {γ : ℝ → ℂ} {lam : ℝ} {L : ℝ → ℝ} (onto : Function.Surjective L)
    (sm : ContDiff ℝ ∞ L) (pos : ∀ s, 0 < deriv L s)
    (shift : ∀ s, L (s+period) = L s + period)
    (p : Migrates (γ ∘ L) lam) : Migrates γ lam := by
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
  have h := relabel p dq qp degree
  have same : (γ ∘ L) ∘ q = γ := funext fun x => congrArg γ (inv x)
  rwa [same] at h

end MigrationGeometry.RestartDuhamel.Charge.Basin
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.relabel
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.original
