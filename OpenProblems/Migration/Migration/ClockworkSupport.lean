import Migration.ClockworkBarrier
import Migration.ClockworkGauge
import Migration.ClockworkCircle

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

variable {P : ℕ → Panel} {k : ℕ → ℝ} {u : ℕ → ℝ → ℝ → ℝ}

theorem Models.support (m : Models P k u) (p : Plan P k) (pos : ∀ i ≤ 453, 0 < k i) :
    Supports P k (Check P k u (· < ·)) := by
  intro j hj a ha h i hi s hs w
  have t := p.age hi hj hs ha w
  let Y := (P j).orbit a ((P j).t a - (P i).t s)
  let σ := moment 0 Y / (period * k i)
  obtain ⟨sm,reg,per,un⟩ := (P j).orbit_regular_all a (sub_pos.mpr t)
  obtain ⟨r⟩ := m.rows i (hi.trans hj) s hs
  have ratio : ∀ x, speed Y x / σ = k i := Square.speed_ratio (pos i (hi.trans hj)) un
  obtain ⟨θ,_,atθ⟩ := h i hi s (Ioo_subset_Icc_self hs) (fun e => (w e).le)
  have pu : Function.Periodic (u i s) period := r.name ▸ r.u.per
  obtain ⟨p₁,p₂⟩ := profile_periodic sm reg per pu σ θ
  have both (x : ℝ) (hx : x ∈ Icc 0 period) :
      25000 * |σ * curvature Y x - u i s (x+θ)| < 1 ∧ |σ^3 * curvatureSecond Y x| / 8 < 1 := by
    have e := atθ x hx
    simp only [errorAt, (P j).measureAt_eq a t.le, max_eq_left (sub_nonneg.mpr t.le)] at e
    exact max_lt_iff.mp e
  refine ⟨r.move ratio θ,?_,?_⟩
  · intro x
    change |σ * curvature Y x - r.u.val (x+θ)| ≤ 4/100000
    rw [r.name]
    refine circle_bound _ p₁ ?_ x
    intro y hy
    linarith only [(both y hy).1]
  · refine circle_bound _ p₂ ?_
    intro y hy
    linarith only [(both y hy).2]

end Panel


end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Models.support
