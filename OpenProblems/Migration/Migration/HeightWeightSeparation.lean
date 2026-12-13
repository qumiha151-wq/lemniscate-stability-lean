import Migration.HeightWeightApplication
import Migration.VariationSeparation

noncomputable section
open Set
open scoped ContDiff
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
open MigrationGeometry.RestartDuhamel
open Flow PhysicalModes OneSided Quarter ExactInitial GeometricRate AngleRecovery
open AngleRecovery.Parametric
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

open Parametric.Evolution

/-- Conditional criterion for the given launch. The only dynamic estimate
required in addition to the input geometry, residual and cumulative cost
is a bound for a quadratic form. No pointwise Jacobi estimate is assumed. -/
theorem migration_of_response
    {γ : ℝ → ℝ → ℂ} {r : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (sb : ContDiff ℝ ∞ (fun s => γ s 0))
    (sf : ContDiff ℝ ∞ (Function.uncurry f)) (sr : ContDiff ℝ ∞ r)
    (hr : ∀ s, 0 < r s) (pf : ∀ s, Function.Periodic (f s) PhysicalModes.period)
    (pg : ∀ s, Function.Periodic (γ s) PhysicalModes.period)
    (vel : ∀ s x, HasDerivAt (γ s) ((r s:ℂ)*direction (f s x)) x)
    {t : ℝ → ℝ} (ct : ContinuousOn t (Ici 0)) (t0 : t 0 = 0)
    (pos : ∀ s, 0 < s → 0 < t s) (sm : ContDiffOn ℝ ∞ t (Ioi 0))
    {S : ℝ} (hs : 0 < S)
    (bend : ∀ a ∈ Ioc 0 S, jetEn 1 (f a) ≤ 400^2 * r a)
    (len : PhysicalModes.period * r 0 ≤ 60)
    (high : ∀ x, (γ 0 x).im ≤ -(7/1000))
    {L : ℝ → ℝ} (cl : ContinuousOn L (Icc 0 S))
    (dl : ∀ a ∈ Ioo 0 S, DifferentiableAt ℝ L a)
    (inc : ∀ a ∈ Ioo 0 S, 0 ≤ deriv L a)
    (total : L S - L 0 ≤ 1/200000)
    (endγ : γ S = curve ∘ label) (endr : r S = launchRadius) (endf : f S = phase)
    {P : ℝ → ℝ → ℝ}
    (cp : ∀ a ∈ Ioo 0 S, ContinuousOn (P a) (Icc 0 (t a)))
    (dp : ∀ a ∈ Ioo 0 S, ∀ u ∈ Ioo 0 (t a), DifferentiableAt ℝ (P a) u)
    (source : ∀ a ∈ Ioo 0 S, defectMass γ (deriv t a) a *
      Real.exp (P a (t a) - P a 0) ≤ (deriv L a)^2)
    (spectral : ∀ (B : Members) (A : ℝ → ℝ → ℝ → ℝ), FromLaunch γ r f B A →
      ∀ a ∈ Ioo 0 S, ∀ u ∈ Ioo 0 (t a), 2*form B (deriv t a) a u ≤
        deriv (P a) u * mass B (deriv t a) a u) :
    ∃ z c X U, PhysicalRun z c X U ∧
      (∀ T : ℝ, 0<T → ElasticSlab curve T X U) ∧ RealizesPhase X ∧
      (∀ x, 0 < (X 0 x).im) ∧ 0 < t S ∧ (∀ x, (X (t S) x).im < -(1/1000)) ∧
      ∃ D : SmoothPeriodicImmersion (Ioi 0), D.position = X ∧ D.HasElasticNormalVelocity := by
  obtain ⟨B,A,p⟩ := from_launch sf sr sb hr pf pg vel
  have budget (a : ℝ) (ha : a ∈ Ioo 0 S) : mass B (deriv t a) a (t a) ≤ (deriv L a)^2 :=
    (p.mass_bound sf sr sb hr pf pg vel a (deriv t a) (pos a ha.1).le
      (cp a ha) (dp a ha) (spectral B A p a ha)).trans (source a ha)
  have top := p.below sf sr hr pf pg vel ct t0 pos sm hs bend len high cl dl inc total budget
  have orb := p.orbits S
  rw [endγ,endr,endf] at orb
  obtain ⟨z,c,X,U,run,all,rep,D,eq,_,flow,_⟩ := actual_smooth
  refine ⟨z,c,X,U,run,all,rep,?_,pos S hs,?_,D,eq,flow⟩
  · intro x
    rw [run.motion.2.1]
    exact lt_of_lt_of_le (by norm_num) (certified_initial_height x)
  intro y
  obtain ⟨x,rfl⟩ := label_regular.1 y
  change ((X (t S) ∘ label) x).im < _
  rw [rep.agree orb (pos S hs)]
  exact top x

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.migration_of_response
