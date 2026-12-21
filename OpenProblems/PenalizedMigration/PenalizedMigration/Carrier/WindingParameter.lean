import PenalizedMigration.Carrier.WindingSymmetry

/-! # Perturb the dimensionless coefficient while retaining smooth dependence on the spatial shift -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
open MigrationGeometry.RestartDuhamel
open PhysicalModes AngularReality AngleRecovery Charge
namespace Winding
set_option maxHeartbeats 425000
variable {h : ℝ} {hh : 0 < h} {m : ℝ} {z w : State h} {d : Launch}

theorem small (hh : 0<h) (d : Data) (base : Feasible hh m (start d 0)) :
    ∃ μ : ℝ → ℝ, ContDiff ℝ ∞ μ ∧ μ =ᶠ[𝓝 0] id ∧
      ∀ a, Feasible hh m (start d (μ a)) := by
  have go : ∀ᶠ a in 𝓝 (0:ℝ), Feasible hh m (start d a) :=
    (start_smooth d).continuous.continuousAt.eventually base.near.2
  obtain ⟨μ,sm,r,e⟩ := Parametric.local_cutoff (J:={a | Feasible hh m (start d a)}) go
  exact ⟨μ,sm,e,r⟩

theorem branch_smooth (hh : 0<h) (d : Data)
    (mom : ∀ j : ℕ, Summable (fun n => Weighted.weight j n * ‖d n‖))
    {μ : ℝ → ℝ} (cm : ContDiff ℝ ∞ μ) (go : ∀ a, Feasible hh m (start d (μ a))) :
    ContDiff ℝ ∞ (fun u : ℝ × ℝ => shift u.2 (branch hh m (start d (μ u.1)))) := by
  let L := fun u : ℝ × ℝ => shiftLaunch u.2 (start d (μ u.1))
  have ok (u : ℝ × ℝ) : Feasible hh m (L u) := ⟨_,(go u.1).solved.shifted u.2⟩
  have sc : ContDiff ℝ ∞ (branch hh m ∘ L) :=
    contDiff_iff_contDiffAt.mpr fun u => (ok u).near.1.comp u (launch_smooth d mom cm).contDiffAt
  have eq : branch hh m ∘ L = (fun u : ℝ × ℝ => shift u.2 (branch hh m (start d (μ u.1)))) :=
    funext (fun u => ((go u.1).solved.shifted u.2).eq)
  rwa [eq] at sc

end Winding

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Winding.small
#print axioms MigrationGeometry.Carrier.Winding.branch_smooth
