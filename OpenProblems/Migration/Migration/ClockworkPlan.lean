import Migration.ClockworkCompare
import Migration.ClockworkProjection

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

def charge (i : ℕ) := 2 * ∑ m ∈ Finset.range (i+1), bill P k m

structure Plan : Prop where
  zero : (P 0).t 0 = 0
  clocks : ∀ i ≤ 453, (P i).Clock
  joins : ∀ i < 453, (P i).Joins (P (i+1))
  paid : ∀ i ≤ 453, (P i).Paid (charge P k i) (allowance i)
  base : ∀ i ≤ 453, ∀ s ∈ Icc 0 (P i).S, 15/2 ≤ (P i).ρ s
  closed : ∀ i ≤ 453, ∀ s ∈ Icc 0 (P i).S, ‖centreDir (P i).f s‖ ≤ 1/100

def Tracked (i : ℕ) (a : ℝ) := Windows ((P i).orbit a) ((P i).t a) (charge P k i)

/-- The monitor is evaluated only on launches strictly before the one
under examination, in order of increasing time to the final slice. -/
structure Prior (j : ℕ) (a : ℝ) : Prop where
  earlier : ∀ i < j, ∀ v ∈ Ioo 0 (P i).S, Tracked P k i v
  local_ : ∀ v ∈ Ioo 0 a, Tracked P k j v

variable {P k} {j : ℕ} {a : ℝ}

theorem Plan.track (p : Plan P k) (hj : j ≤ 453) (ha : a ∈ Ioo 0 (P j).S)
    (own : (P j).SliceTest ((P j).orbit a) ((P j).t a) (k j) a)
    (older : ∀ i < j, (P i).SliceTest ((P j).orbit a) ((P j).t a) (k i) (P i).S) :
    Tracked P k j a := by
  have c := p.clocks j hj
  have step := (P j).start_step c ⟨ha.1,ha.2.le⟩ own
  have le := (((P j).monotone c) (P j).start (Ioo_subset_Icc_self ha) ha.1).le
  have acc := history P k p.zero (fun i hi => p.clocks i (by omega))
    (fun i hi => p.joins i (by omega)) older le step
  rw [Tracked,charge,Finset.sum_range_succ]
  convert acc using 1
  unfold bill
  ring

theorem Plan.ordered (p : Plan P k) {i : ℕ} (hi : i ≤ j) (hj : j ≤ 453)
    {s : ℝ} (hs : s ∈ Icc 0 (P i).S) :
    (P i).t s ≤ (P j).t (P j).S := by
  induction j, hi using Nat.le_induction with
  | base => exact ((P i).monotone (p.clocks i hj)).monotoneOn hs (P i).final_mem hs.2
  | succ j _ ih =>
    have e := ih (by omega)
    rw [(p.joins j (by omega)).time] at e
    exact e.trans (((P _).monotone (p.clocks _ hj)).monotoneOn
      (P _).start (P _).final_mem (P _).size.le)

theorem Plan.nonneg (p : Plan P k) (hj : j ≤ 453) (ha : a ∈ Icc 0 (P j).S) :
    0 ≤ (P j).t a := (P j).t0.trans
      (((P j).monotone (p.clocks j hj)).monotoneOn (P j).start ha ha.1)

end Panel


end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Plan.track
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Plan.ordered
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Plan.nonneg
