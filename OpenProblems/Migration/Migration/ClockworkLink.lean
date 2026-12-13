import Migration.ClockworkPlan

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

variable {P : ℕ → Panel} {k : ℕ → ℝ} {i j : ℕ} {s a : ℝ}

def cumulative (j : ℕ) := ∑ m ∈ Finset.range (j+1), allowance m

theorem cumulative_le (hj : j ≤ 453) : cumulative j ≤ 1/200000 := by
  unfold cumulative
  have m := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (show j+1 ≤ 454 by omega))
    (f:=allowance) (fun _ _ _ => by unfold allowance cost; positivity)
  exact m.trans (full_allowance.trans_le (by norm_num))

/-- Even if the current launch has not yet been controlled, all
strictly earlier launches give a bound on its observed length. -/
theorem Plan.compare (p : Plan P k) (hi : i ≤ j) (hj : j ≤ 453)
    (hs : s ∈ Icc 0 (P i).S) (ha : a ∈ Icc 0 (P j).S) (within : i = j → s ≤ a)
    (q : Prior P k j a) :
    |(P j).measureAt a ((P i).t s) - (P i).measureAt s ((P i).t s)| ≤
      400 * cumulative j := by
  have h0 := p.nonneg (hi.trans hj) hs
  induction j, hi using Nat.le_induction generalizing a with
  | base =>
    have d := (p.paid i hj).partial_length (p.clocks i hj)
      hs.1 ha.2 (within rfl) h0 le_rfl
      (fun v hv => q.local_ v ⟨hs.1.trans_lt hv.1,hv.2⟩)
    apply d.trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    unfold cumulative
    rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_left (Finset.sum_nonneg (fun _ _ => by unfold allowance cost; positivity))
  | succ j ij ih =>
    have ht := p.ordered ij (show j ≤ 453 by omega) hs
    rw [(p.joins j (by omega)).time] at ht
    have d := (p.paid (j+1) hj).partial_length (p.clocks _ hj)
      le_rfl ha.2 ha.1 h0 ht q.local_
    have t := ih (show j ≤ 453 by omega) (P j).final_mem (fun e => by subst i; exact hs.2)
      ⟨fun u hu => q.earlier u (by omega),q.earlier j (by omega)⟩
    rw [(p.joins j (by omega)).measure_eq] at t
    apply (abs_sub_le _ ((P (j+1)).measureAt 0 ((P i).t s)) _).trans
    apply (add_le_add d t).trans
    rw [show cumulative (j+1) = cumulative j + allowance (j+1) from Finset.sum_range_succ ..]
    exact le_of_eq (by ring)

end Panel


end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.cumulative_le
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Plan.compare
