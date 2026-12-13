import Migration.ClockworkFirst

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

variable (P : ℕ → Panel) (k : ℕ → ℝ)

def WhenSafe : Prop :=
  ∀ j ≤ 453, ∀ a ∈ Ioo 0 (P j).S, Safe P j a →
    (P j).SliceTest ((P j).orbit a) ((P j).t a) (k j) a ∧
    ∀ i < j, (P i).SliceTest ((P j).orbit a) ((P j).t a) (k i) (P i).S

variable {P k}

/-- At a first failure the length estimate uses only strictly earlier
launches. In particular it never needs estimates at a bad launch. -/
theorem Plan.safe (p : Plan P k) (h : WhenSafe P k) (j : ℕ) (hj : j ≤ 453) :
    ∀ a ∈ Icc 0 (P j).S, Safe P j a := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro b hb
    by_contra bad
    obtain ⟨a,ha,fail,good⟩ := first_failure P hb bad
    have q : Prior P k j a := by
      constructor
      · intro i hi v hv
        have hi' : i ≤ 453 := by omega
        obtain ⟨own,older⟩ := h i hi' v hv (ih i hi hi' v (Ioo_subset_Icc_self hv))
        exact p.track hi' hv own older
      · intro v hv
        have mv : v ∈ Ioo 0 (P j).S := ⟨hv.1,hv.2.trans_le ha.2⟩
        obtain ⟨own,older⟩ := h j hj v mv (good v hv)
        exact p.track hj mv own older
    apply fail
    intro i hi s hs sub
    exact (p.compare hi hj hs ha sub q).trans_lt (by linarith only [cumulative_le hj])

theorem Plan.tube (p : Plan P k) (h : WhenSafe P k) (j : ℕ) (hj : j ≤ 453) :
    Tube P k j := fun a ha => h j hj a ha (p.safe h j hj a (Ioo_subset_Icc_self ha))

end Panel


end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Plan.safe
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Plan.tube
