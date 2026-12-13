import Migration.ContinuationNested
import Migration.ContinuationLabels
import Migration.ReferenceLocalExistence

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery
open PhysicalModes
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


open Flow GeometricRate MaterialGauge

/-- The order of the quantifiers fixes both position and tangential speed
before choosing a time horizon. -/
def GlobalElastic (γ : ℝ → ℂ) :=
  ∃ (X : ℝ → ℝ → ℂ) (A : ℝ → ℝ → ℝ), ∀ T : ℝ, 0<T → ElasticSlab γ T X A

theorem global_from_uniform_angle {γ : ℝ → ℂ} (perγ : Function.Periodic γ PhysicalModes.period)
    (f : ℝ → ℝ) (per : Function.Periodic f PhysicalModes.period) (sm : ContDiff ℝ ∞ f)
    {r : ℝ} (hr : 0<r) (vel : ∀ s, HasDerivAt γ ((r:ℂ)*direction (f s)) s) :
    GlobalElastic γ := by
  obtain ⟨h,hh,launch⟩ := uniform_launch (norm_nonneg (realData f per sm))
  obtain ⟨θ,p,init⟩ := launch f per sm le_rfl
  obtain ⟨X,A,c,motion,_,_⟩ := p.global_motion hh perγ hr (by rw [init]; exact vel)
  exact ⟨X,A,motion⟩

/-- A closed smooth immersion of turning number zero has a global
elastic motion after the explicit orientation-preserving arclength change. -/
theorem global_zero_turn_reparam {γ : ℝ → ℂ} {P : ℝ} (hP : 0<P)
    (per : Function.Periodic γ P) (sm : ContDiff ℝ ∞ γ) (reg : ∀ s,deriv γ s≠0)
    (zero : (∫s in 0..P,speed γ s*curvature γ s)=0) :
    ∃ L : ℝ → ℝ, Function.Surjective L ∧ ContDiff ℝ ∞ L ∧
      (∀ s,0<deriv L s) ∧ (∀ s,L (s+PhysicalModes.period)=L s+P) ∧ GlobalElastic (γ ∘ L) := by
  let D : SmoothPeriodicImmersion (univ : Set ℝ) := {
    time_open := isOpen_univ
    period := P
    period_pos := hP
    position := fun _ => γ
    joint_smooth := sm.comp_contDiffOn contDiffOn_snd
    periodic := fun _ _ => per
    immersion := fun _ _ => reg }
  let Q := uniformMap D PhysicalModes.period_pos
  have ht := mem_univ (0:ℝ)
  obtain ⟨θ,sθ,pθ,fθ⟩ := MaterialAngle.exists_periodic_lift D inferInstance ht zero
  let L := Q.q 0
  let f := θ 0 ∘ L
  have dL : ContDiff ℝ ∞ L := joint_smooth_space_slice Q.smooth ht
  have shift := Q.degreeOne 0 ht
  have df : ContDiff ℝ ∞ f := (joint_smooth_space_slice sθ ht).comp dL
  have pf : Function.Periodic f PhysicalModes.period := fun s => by
    change θ 0 (Q.q 0 (s+Q.period))=θ 0 (Q.q 0 s)
    rw [shift,pθ 0 ht]
  have cper : Function.Periodic (γ ∘ L) PhysicalModes.period := Q.reparam.periodic 0 ht
  let ρ := uniformRadius D PhysicalModes.period 0
  have pos : 0<ρ := uniformRadius_pos D ht PhysicalModes.period_pos
  refine ⟨L,uniformLabel_onto D PhysicalModes.period_pos ht,dL,Q.positive 0 ht,shift,
    global_from_uniform_angle cper f pf df pos ?_⟩
  intro s
  have e := position_hasDerivAt (Q.reparam.position_slice_smooth ht) (Q.reparam.immersion 0 ht) s
  rw [uniformMap_speed D PhysicalModes.period_pos ht, Q.tangent_eq ht] at e
  change HasDerivAt (γ ∘ L) (ρ • tangent γ (L s)) s at e
  have eq : tangent γ (L s)=direction (f s) := fθ 0 ht (L s)
  rwa [eq,Complex.real_smul] at e

/-- For a smooth immersion of period 2π and total curvature zero, the
solution starts at the given curve point by point, in its original labels. -/
theorem global_zero_turn {γ : ℝ → ℂ}
    (per : Function.Periodic γ PhysicalModes.period) (sm : ContDiff ℝ ∞ γ)
    (reg : ∀ s,deriv γ s≠0)
    (zero : (∫s in 0..PhysicalModes.period,speed γ s*curvature γ s)=0) :
    GlobalElastic γ := by
  obtain ⟨L,onto,dL,pos,deg,X,A,motion⟩ :=
    global_zero_turn_reparam PhysicalModes.period_pos per sm reg zero
  obtain ⟨Z,B,all,_⟩ := global_original_labels onto dL pos deg motion
  exact ⟨Z,B,all⟩

end MigrationGeometry.RestartDuhamel.AngleRecovery
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.global_from_uniform_angle
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.global_zero_turn_reparam
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.global_zero_turn
