import Migration.SquareWindows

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

open Flow GeometricRate
open Flow.SmoothPeriodicImmersion

variable {γ : ℝ → ℝ → ℂ} {r : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
  {B : Members} {A : ℝ → ℝ → ℝ → ℝ}


/-- Integration in a reference clock. The actual radius R and reference
radius ρ need only obey the fourth-power comparison on the open slab. -/
theorem Windows.reference_step {X : ℝ → ℝ → ℂ} {a b e h k : ℝ}
    (old : Windows X a e) (ha : 0 ≤ a) (ab : a ≤ b)
    {τ R ρ : ℝ → ℝ} (ct : ContinuousOn τ (Icc a b))
    (clock : ∀ u ∈ Ioo a b, HasDerivAt τ (1 / ρ u ^ 4) u)
    (span : τ b - τ a ≤ h) (hk : 0 < k)
    (refpos : ∀ u ∈ Ioo a b, 0 < ρ u)
    (compare : ∀ u ∈ Ioo a b, ρ u ^ 4 ≤ (1005/1000) * R u ^ 4)
    (witness : ∀ u ∈ Ioo a b, Nonempty (Square.Certificate (X u) (R u / k))) :
    Windows X b (e + 2*(1005/1000)*h*k^4) := by
  let g := 2*(1005/1000)*k^4
  have gp : 0 < g := by unfold g; positivity
  have d (u : ℝ) (hu : u ∈ Ioo a b) :
      HasDerivAt (fun v => g * τ v) (g * (1 / ρ u ^ 4)) u := (clock u hu).const_mul g
  refine old.step (P:=fun u => g*τ u) ha ab (continuousOn_const.mul ct)
    (fun u hu => (d u hu).differentiableAt) ?_ ?_
  · intro u hu
    refine ⟨R u/k, witness u hu, ?_⟩
    rw [(d u hu).deriv]
    have hr := refpos u hu
    calc
      (2:ℝ) ≤ 2*((1005/1000)*R u ^ 4)/(ρ u ^ 4) :=
        (le_div_iff₀ (pow_pos hr 4)).mpr (mul_le_mul_of_nonneg_left (compare u hu) (by norm_num))
      _ = _ := by unfold g; field_simp
  · rw [←mul_sub]
    exact (mul_le_mul_of_nonneg_left span gp.le).trans_eq (by unfold g; ring)

end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Windows.reference_step
