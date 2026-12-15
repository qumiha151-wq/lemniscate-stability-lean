import Migration.DirectEndpoints

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
open PhysicalModes GeometricRate Flow ProjectedAngle Evolution HeightWeight HeatBudget
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

/-- A single time weight, accumulated from the terminal section. -/
def Light (P : ℕ → Panel) (k : ℕ → ℝ) : Prop :=
  ∀ j ≤ 453, (P j).integralMass * Real.exp (charge P k j) ≤ 1/10^28

/-- Only scalar inequalities on a reference path. No assumptions on the
evolution, perturbations, auxiliary matrix fields or launch coordinates. -/
structure MirrorPath (P : ℕ → Panel) (k : ℕ → ℝ) : Prop where
  zero : (P 0).t 0 = 0
  clocks : ∀ i ≤ 453, (P i).Clock
  joins : ∀ i < 453, (P i).Joins (P (i+1))
  roots : ∀ i ≤ 453, 4 ≤ k i ∧ k i ≤ 263
  radius : ∀ i ≤ 453, ∀ s ∈ Icc 0 (P i).S, 15/2 ≤ (P i).ρ s ∧ (P i).ρ s ≤ 15
  close : ∀ i ≤ 453, ∀ s ∈ Icc 0 (P i).S, ‖centreDir (P i).f s‖ ≤ 1/10^18
  mirror : ∀ i ≤ 453, ∀ s ∈ Icc 0 (P i).S, Square.MirrorCheck (k i) ((P i).f s)
  scales : ∀ i ≤ 453, ∀ s ∈ Icc 0 (P i).S, ∀ j ≤ 453, ∀ v ∈ Icc 0 (P j).S,
    (P i).t s ≤ (P j).t v → (P j).t v-(P i).t s ≤ 16^4 * span (k i) → 9/10 * k j ≤ k i
  cap : BillCap P k
  peak : ∀ j ≤ 453, ∀ v ∈ Icc 0 (P j).S, Real.sqrt ((P j).loadMass v / period) * 10^13 ≤ (k j)^4
  light : Light P k

namespace MirrorPath
variable {P : ℕ → Panel} {k : ℕ → ℝ} (h : MirrorPath P k)
include h

theorem positive (i : ℕ) (hi : i ≤ 453) : 0 < k i := by linarith only [(h.roots i hi).1]

theorem bend (i : ℕ) (hi : i ≤ 453) : (P i).Bending := by
  intro s hs
  have m := Ioc_subset_Icc_self hs
  have kp := h.positive i hi
  apply (P i).coarse_energy (h.radius i hi s m).1 ((h.close i hi s m).trans (by norm_num))
  intro x _
  have first := (h.mirror i hi s m).first x
  rw [Square.rootJet,iteratedDeriv_one,pow_one,abs_div,abs_of_pos kp,div_le_iff₀ kp] at first
  linarith only [first,(h.roots i hi).2]

theorem plan : Plan P k := by
  refine ⟨h.zero,h.clocks,h.joins,?_,fun i hi s hs => (h.radius i hi s hs).1,
    fun i hi s hs => (h.close i hi s hs).trans (by norm_num)⟩
  intro i hi
  have lo : 12 ≤ units i := by unfold units; split_ifs <;> decide
  have u : (12:ℝ) ≤ (units i:ℝ) := by exact_mod_cast lo
  refine ⟨h.bend i hi,by unfold allowance cost; positivity,(h.light i hi).trans ?_⟩
  have q : 1/10^14 ≤ allowance i := by unfold allowance cost; linarith only [u]
  exact (show (1:ℝ)/10^28 ≤ (1/10^14)^2 by norm_num).trans
    (pow_le_pow_left₀ (by norm_num) q 2)

end MirrorPath

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.MirrorPath.positive
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.MirrorPath.bend
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.MirrorPath.plan
