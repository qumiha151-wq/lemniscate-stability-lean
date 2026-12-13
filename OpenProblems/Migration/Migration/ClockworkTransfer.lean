import Migration.ClockworkInduction
import Migration.ClockworkRatio
import Migration.ClockworkShape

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

/-- For a launch one can assume length comparability on its whole history.
Comparisons are required only at positive ages and inside the open panels. -/
def Shapes : Prop :=
  ∀ j ≤ 453, ∀ a ∈ Ioo 0 (P j).S, Within P j a →
    ∀ i ≤ j, ∀ s ∈ Ioo 0 (P i).S, (i = j → s < a) →
      Square.Matches ((P j).orbit a ((P j).t a - (P i).t s)) (k i)

variable {P k}

theorem Plan.whenSafe (p : Plan P k) (pos : ∀ i ≤ 453, 0 < k i)
    (shape : Shapes P k) : WhenSafe P k := by
  intro j hj a ha safe
  have near := p.within hj ha safe
  have one (i : ℕ) (hi : i ≤ j) (s : ℝ) (hs : s ∈ Ioo 0 (P i).S) (w : i = j → s < a) :
      Controls ((P j).orbit a ((P j).t a - (P i).t s)) (rate (k i) / (P i).ρ s ^ 4) := by
    obtain ⟨sm,reg,per,un⟩ := (P j).orbit_regular_all a (sub_pos.mpr (p.age hi hj hs ha w))
    have rp := (P i).hr s (Ioo_subset_Icc_self hs)
    apply (shape j hj a ha near i hi s hs w).controls sm reg per un (pos i (hi.trans hj)) rp
    exact (mul_le_mul_of_nonneg_left (by norm_num) (mul_pos period_pos rp).le).trans
      (near i hi s hs w).1
  constructor
  · intro s hs
    exact one j le_rfl s ⟨hs.1,hs.2.trans ha.2⟩ (fun _ => hs.2)
  · intro i hi s hs
    exact one i hi.le s hs (fun e => False.elim (hi.ne e))

theorem Plan.tubes (p : Plan P k) (pos : ∀ i ≤ 453, 0 < k i) (shape : Shapes P k) :
    ∀ j ≤ 453, Tube P k j := p.tube (p.whenSafe pos shape)

theorem Plan.history_lengths (p : Plan P k) (pos : ∀ i ≤ 453, 0 < k i) (shape : Shapes P k)
    (j : ℕ) (hj : j ≤ 453) (a : ℝ) (ha : a ∈ Ioo 0 (P j).S) : Within P j a :=
  p.within hj ha (p.safe (p.whenSafe pos shape) j hj a (Ioo_subset_Icc_self ha))

end Panel


end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Plan.whenSafe
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Plan.tubes
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Plan.history_lengths
