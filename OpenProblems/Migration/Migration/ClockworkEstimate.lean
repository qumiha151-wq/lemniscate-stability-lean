import Migration.ClockworkEnergy
import Migration.ClockworkDual
import Migration.ClockworkMoving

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

open Flow GeometricRate ProjectedAngle


namespace Panel

open Evolution HeightWeight

/-- A pointwise shape comparison for any smooth constant-speed family.
Only one angular translation is differentiated, independently of x.
The estimates on the normal variation require no third derivative. -/
theorem shifted_estimate {I : Set ℝ} (C : SmoothPeriodicImmersion I) {t : ℝ}
    (ht : t ∈ I) (per : C.period = period) {r θ : ℝ → ℝ} {d k V B M F H : ℝ}
    (hr : HasDerivAt r d t) (un : ∀ s ∈ I, ∀ x, speed (C.position s) x = r s)
    (hθ : HasDerivAt θ (-(C.frameTangential t 0)/r t) t)
    (kp : 0 < k) (mp : 0 ≤ M)
    (v : ∀ x, |r t/k*curvature (C.position t) x| ≤ V)
    (w : ∀ x, |(r t/k)^2*curvatureGradient (C.position t) x| ≤ B)
    (l2 : (∫ x in (0:ℝ)..period, (C.frameNormal t x)^2) ≤ period * M^2)
    (z : ∀ x, |C.frameNormal t x| ≤ F)
    (jet : ∀ x, |(r t)^2*scalarArcJet (C.position t) (C.frameNormal t) 2 x| ≤ H)
    (x : ℝ) :
    |deriv (fun s => r s/k * curvature (C.position s) (x+θ s)) t| ≤
      (V + period/2*k*B)*(k*V*M/r t) + (H + (k*V)^2*F)/(r t*k) := by
  have rp : 0 < r t := by
    rw [← un t ht 0]
    exact speed_pos (C.immersion t ht) 0
  have rateR (y : ℝ) : deriv (fun s => speed (C.position s) y) t = d := by
    have eq : (fun s => speed (C.position s) y) =ᶠ[𝓝 t] r := by
      filter_upwards [C.time_open.mem_nhds ht] with s hs
      exact un s hs y
    exact eq.deriv_eq.trans hr.deriv
  have b := drift_energy C ht per kp (un t ht) rateR v l2 (x+θ t)
  rw [(shift_rate C ht (k:=k) hr (un t ht) hθ x).deriv]
  exact moving_cost kp rp mp (v _) (w _) b (z _) (jet _)

end Panel


end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.shifted_estimate
