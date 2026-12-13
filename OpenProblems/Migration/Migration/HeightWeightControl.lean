import Migration.HeightWeightFlux
import Migration.ResponseGrowth

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel
open Filter
open scoped Topology
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


open PhysicalModes
namespace AngleRecovery

namespace Parametric

open Flow
open Flow.SmoothPeriodicImmersion

namespace HeightWeight


/-- Integrated estimate on one smooth segment, including both endpoints. -/
theorem moment_growth
    (D : SmoothPeriodicImmersion (Ioi 0)) (per : D.period = PhysicalModes.period)
    {α K Q T : ℝ} (ha : 0 ≤ α) (hk : 0 ≤ K) (hq : 0 ≤ Q) (ht : 0<T)
    (cm : ContinuousOn (fun a => moment α (D.position a)) (Icc 0 T))
    (geo : ∀ s ∈ Ioc 0 T,
      (∫ x in (0:ℝ)..PhysicalModes.period,
        curvature (D.position s) x ^ 2 * speed (D.position s) x) ≤ K^2 ∧
      ∃ R : ℝ, 0<R ∧ (∀ x, speed (D.position s) x = R) ∧ 1/(PhysicalModes.period*R)+α/2 ≤ Q^2)
    {L : ℝ → ℝ} (cl : ContinuousOn L (Icc 0 T))
    (dl : ∀ s ∈ Ioo 0 T, DifferentiableAt ℝ L s)
    (inc : ∀ s ∈ Ioo 0 T, 0 ≤ deriv L s)
    (cost : ∀ s ∈ Ioo 0 T, (∫ x in (0:ℝ)..PhysicalModes.period,
        D.frameNormal s x ^ 2 * speed (D.position s) x) ≤ (deriv L s)^2)
    : moment α (D.position T) ≤ moment α (D.position 0) *
        Real.exp ((α*Q + K*Q^2)*(L T - L 0)) := by
  let k := α*Q + K*Q^2
  let M := fun s => moment α (D.position s)
  let P := fun s => k*L s
  have cp : ContinuousOn P (Icc 0 T) := continuousOn_const.mul cl
  have dp (s : ℝ) (hs : s ∈ Ioo 0 T) : HasDerivAt P (k*deriv L s) s :=
    (dl s hs).hasDerivAt.const_mul k
  have rate (s : ℝ) (hs : s ∈ Ioo 0 T) : deriv M s ≤ deriv P s * M s := by
    obtain ⟨curv,R,pr,un,cap⟩ := geo s ⟨hs.1,hs.2.le⟩
    have pd : Function.Periodic (D.position s) PhysicalModes.period := by
      rw [←per]; exact D.periodic s hs.1
    exact (moment_rate D per α hs.1).deriv.trans_le
      ((flux_bound ha hk hq (inc s hs) (D.position_slice_smooth hs.1) pd (D.immersion s hs.1)
        (D.frameNormal_smooth hs.1).continuous pr un cap curv (cost s hs)).trans_eq
        (congrArg (· * M s) (dp s hs).deriv.symm))
  rw [mul_sub]
  exact primitive_bound ht.le cm cp (fun _ hs => (moment_rate D per α hs.1).differentiableAt)
    (fun s hs => (dp s hs).differentiableAt) rate

/-- An exponential height moment converts integrated normal L² length
directly into a support bound. The transfer needs total bending energy,
without any pointwise curvature or Jacobi bound. -/
theorem transfer
    (D : SmoothPeriodicImmersion (Ioi 0)) (per : D.period = PhysicalModes.period)
    {α K Q T : ℝ} (ha : 0 ≤ α) (hk : 0 ≤ K) (hq : 0 ≤ Q) (ht : 0<T)
    (cm : ContinuousOn (fun a => moment α (D.position a)) (Icc 0 T))
    (geo : ∀ s ∈ Ioc 0 T,
      (∫ x in (0:ℝ)..PhysicalModes.period,
        curvature (D.position s) x ^ 2 * speed (D.position s) x) ≤ K^2 ∧
      ∃ R : ℝ, 0<R ∧ (∀ x, speed (D.position s) x = R) ∧ 1/(PhysicalModes.period*R)+α/2 ≤ Q^2)
    {L : ℝ → ℝ} (cl : ContinuousOn L (Icc 0 T))
    (dl : ∀ s ∈ Ioo 0 T, DifferentiableAt ℝ L s)
    (inc : ∀ s ∈ Ioo 0 T, 0 ≤ deriv L s)
    (cost : ∀ s ∈ Ioo 0 T, (∫ x in (0:ℝ)..PhysicalModes.period,
        D.frameNormal s x ^ 2 * speed (D.position s) x) ≤ (deriv L s)^2)
    (x : ℝ) :
    Real.exp (α*((D.position T) x).im) ≤ Q^2 * (moment α (D.position 0) *
      Real.exp ((α*Q + K*Q^2)*(L T - L 0))) := by
  obtain ⟨_,R,pr,un,cap⟩ := geo T ⟨ht,le_rfl⟩
  have pd : Function.Periodic (D.position T) PhysicalModes.period := by
    rw [←per]; exact D.periodic T ht
  refine (peak ha (D.position_slice_smooth ht) pd pr un cap x).trans
    (mul_le_mul_of_nonneg_left ?_ (sq_nonneg Q))
  exact moment_growth D per ha hk hq ht cm geo cl dl inc cost

end HeightWeight

end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeightWeight.moment_growth
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeightWeight.transfer
