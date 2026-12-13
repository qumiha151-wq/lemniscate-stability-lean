import Migration.LabelStep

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
open Evolution

variable (P : ℕ → Panel) (k : ℕ → ℝ)

/-- Each full reference panel contributes its own constant. -/
def bill (i : ℕ) : ℝ := (1005/1000)*(P i).S*(k i)^4

theorem history {n : ℕ} {X : ℝ → ℝ → ℂ} {T e : ℝ}
    (zero : (P 0).t 0 = 0)
    (clock : ∀ i < n, (P i).Clock)
    (joins : ∀ i < n, (P i).Joins (P (i+1)))
    (test : ∀ i < n, (P i).SliceTest X T (k i) (P i).S)
    (le : (P n).t 0 ≤ T)
    (old : Windows X (T-(P n).t 0) e) :
    Windows X T (e + 2 * ∑ i ∈ Finset.range n, bill P k i) := by
  induction n generalizing e with
  | zero => simpa only [zero,sub_zero,Finset.range_zero,Finset.sum_empty,mul_zero,add_zero] using old
  | succ n ih =>
    have j := (joins n (by omega)).time
    rw [← j] at old le
    have c := clock n (by omega)
    have step := (P n).advance c ⟨(P n).size,le_rfl⟩ le old (test n (by omega))
    have new_le := (((P n).monotone c) (P n).start (P n).final_mem (P n).size).le.trans le
    have acc := ih (fun i hi => clock i (by omega)) (fun i hi => joins i (by omega))
      (fun i hi => test i (by omega)) new_le step
    rw [Finset.sum_range_succ]
    convert acc using 1
    unfold bill
    ring

/-- The latest panel is traversed only as far as the launch parameter.
Every earlier index is a full panel in this backwards enumeration. -/
def Tube (j : ℕ) : Prop :=
  ∀ a ∈ Ioo 0 (P j).S,
    (P j).SliceTest ((P j).orbit a) ((P j).t a) (k j) a ∧
    ∀ i < j, (P i).SliceTest ((P j).orbit a) ((P j).t a) (k i) (P i).S

theorem growth {j : ℕ} (zero : (P 0).t 0 = 0)
    (clock : ∀ i ≤ j, (P i).Clock)
    (joins : ∀ i < j, (P i).Joins (P (i+1)))
    (test : Tube P k j) :
    (P j).Growth (2 * ∑ i ∈ Finset.range (j+1), bill P k i) := by
  intro a ha
  obtain ⟨half,full⟩ := test a ha
  have hb : a ∈ Ioc 0 (P j).S := ⟨ha.1,ha.2.le⟩
  have c := clock j le_rfl
  have step := (P j).start_step c hb half
  have le := (((P j).monotone c) (P j).start (Ioc_subset_Icc_self hb) ha.1).le
  have acc := history P k zero (fun i hi => clock i hi.le) joins full le step
  rw [Finset.sum_range_succ]
  convert acc using 1
  unfold bill
  ring

end Panel

end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.history
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.growth
