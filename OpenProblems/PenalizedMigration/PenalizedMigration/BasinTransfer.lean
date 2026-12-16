import PenalizedMigration.BasinBase
import PenalizedMigration.BasinLift

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.Charge.Basin
open PhysicalModes AngularReality AngleRecovery Parametric GeometricRate
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

variable {h : ℝ} {γ : ℝ → ℂ} {r c lam : ℝ}

theorem realize (hh : 0<h) (hr : 0<r) (pg : Function.Periodic γ period)
    (f : ℝ → ℝ) (pf : Function.Periodic f period) (sf : ContDiff ℝ ∞ f)
    (v : ∀ x, HasDerivAt γ ((r:ℂ)*direction (f x)) x)
    {m : ℝ → ℝ} (cm : ContDiff ℝ ∞ m) (near : m =ᶠ[𝓝 0] id)
    (okay : ∀ a, good hh (γ 0,r,realData f pf sf) (m a))
    (hc : 0<c) (fixed : m (lam*(c*r)^2) = lam*(c*r)^2) : Reaches γ c lam := by
  let a := lam*(c*r)^2
  let z := fun u => solve hh (start (realData f pf sf) (m u))
  let A := fun u => nativePhase hh (z u).1
  let M := fun u => amount hh (z u)
  obtain ⟨q,ini,m0⟩ := family hh f pf sf cm near (fun u => (okay u).1)
  have p : Deformation h (A 0) A M := q
  have first : A 0 0 = f := ini
  have w : ∀ x, HasDerivAt γ ((r:ℂ)*direction (A 0 0 x)) x := by
    rw [first]
    exact v
  apply from_signs p hh hr pg w a _ hc ((m0 a).trans fixed)
  intro x hx
  rw [←reconstruct p _ _ a (left_mem_Icc.mpr hh.le),
    ←reconstruct p _ _ a (right_mem_Icc.mpr hh.le)]
  exact (okay a).2 x hx

/-- All data in a common product neighbourhood that describe closed
constant-speed immersions give strict crossings, in material coordinates.
The same radius works for all physical scales and length penalties. -/
theorem transfer (hh : 0<h) {q : Label} (pq : good hh q 0) :
    ∃ ε : ℝ, 0<ε ∧
    ∀ (γ : ℝ → ℂ) (r : ℝ) (f : ℝ → ℝ)
      (pf : Function.Periodic f period) (sf : ContDiff ℝ ∞ f),
      0<r → Function.Periodic γ period →
      (∀ x, HasDerivAt γ ((r:ℂ)*direction (f x)) x) →
      dist (γ 0,r,realData f pf sf) q < ε →
      ∀ c lam : ℝ, 0<c → |lam*(c*r)^2| < ε → Reaches γ c lam := by
  obtain ⟨d,pos,win⟩ := window hh pq
  obtain ⟨m,cm,b,near⟩ := local_cutoff (Metric.ball_mem_nhds (0:ℝ) pos)
  obtain ⟨e,he,cut⟩ := Metric.mem_nhds_iff.mp near
  refine ⟨min d e,lt_min pos he,?_⟩
  intro y R f pf sf hR per v dist c lam hc charge
  have range (u : ℝ) : |m u| < d := by
    simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using b u
  refine realize hh hR per f pf sf v cm near
    (fun u => win _ (lt_of_lt_of_le dist (min_le_left _ _)) _ (range u)) hc ?_
  apply cut
  rw [Metric.mem_ball,Real.dist_eq,sub_zero]
  exact lt_of_lt_of_le charge (min_le_right _ _)

end MigrationGeometry.RestartDuhamel.Charge.Basin
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.realize
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.transfer
