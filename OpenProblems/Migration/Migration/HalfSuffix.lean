import Migration.HalfWide

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
open PhysicalModes GeometricRate Flow ProjectedAngle Evolution HeightWeight HeatBudget
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {P : ℕ → Panel} {k : ℕ → ℝ} {u : ℕ → ℝ → ℝ → ℝ}
  {i j : ℕ} {a s : ℝ}

/-- Sum only the rates up to the observation. Later rates play no role. -/
def expense (P : ℕ → Panel) (k : ℕ → ℝ) (i j : ℕ) : ℝ :=
  (∑ l ∈ Finset.range (j+1), bill P k l) - ∑ l ∈ Finset.range i, bill P k l

theorem expense_self : expense P k i i = bill P k i := by
  rw [expense,Finset.sum_range_succ,add_sub_cancel_left]

theorem expense_step : expense P k i j = expense P k (i+1) j + bill P k i := by
  unfold expense
  rw [Finset.sum_range_succ (n:=i)]
  ring

theorem Plan.track_to (p : Plan P k) (hi : i ≤ j) (hj : j ≤ 453) (ha : a ∈ Ioo 0 (P j).S)
    (own : (P j).SliceTest ((P j).orbit a) ((P j).t a) (k j) a)
    (old : ∀ l < j, (P l).SliceTest ((P j).orbit a) ((P j).t a) (k l) (P l).S) :
    Windows ((P j).orbit a) ((P j).t a - (P i).t 0) (2*expense P k i j) := by
  induction hi using Nat.decreasingInduction with
  | self =>
    rw [expense_self]
    exact (P j).start_step (p.clocks j hj) ⟨ha.1,ha.2.le⟩ own
  | of_succ i hi ih =>
    rw [← (p.joins i (by omega)).time] at ih
    have le := p.age_le (show i ≤ j by omega) hj (P i).final_mem
      (Ioo_subset_Icc_self ha) (fun e => False.elim (by omega))
    rw [expense_step,mul_add]
    exact (P i).advance (p.clocks i (by omega)) ⟨(P i).size,le_rfl⟩ le ih
      (old i (by omega))

theorem Plan.mass_to (p : Plan P k) (d : Wide P k u) (data : UniformData P k u)
    (hi : i ≤ j) (hj : j ≤ 453) (hs : s ∈ Icc 0 (P i).S)
    (ha : a ∈ Ioo 0 (P j).S)
    (strict : AllSlices P (Guarded P (Interior P k u)) j a)
    {t : ℝ} (ht : t ∈ Icc 0 ((P j).t a - (P i).t s)) :
    Evolution.mass (P j).run.B (deriv (P j).t a) a t ≤ (P j).loadMass a * Real.exp (2*expense P k i j) := by
  have gate := data.gate p (fun n hn => zero_lt_one.trans_le (d.scales.roots n hn).1)
  obtain ⟨own,old⟩ := gate.test j hj a ha strict
  have w := p.track_to hi hj ha own old
  have le := ((P i).monotone (p.clocks i (hi.trans hj))).monotoneOn (P i).start hs hs.1
  obtain ⟨e,he,cut⟩ := shorten w (t:=t) ⟨ht.1,ht.2.trans (sub_le_sub_left le _)⟩
  let D := P j
  have et : D.t ∘ D.run.χ =ᶠ[𝓝 a] D.t :=
    (D.run.local_id a (Ioo_subset_Icc_self ha)).mono fun _ h => congrArg D.t h
  have h := D.run.flows.mass_windows D.run.data.phase D.run.data.scale D.run.data.origin
    D.run.data.pos D.run.data.periodic_phase D.run.data.periodic_curve D.run.data.velocity
    a (deriv (D.t ∘ D.run.χ) a) cut
  rw [D.mass (Ioo_subset_Icc_self ha),et.deriv_eq] at h
  have dc := (contDiff_infty_iff_deriv.mp D.st).2.continuous
  have n := (raw_continuous D.sf D.sr D.sb D.pf D.hr D.small dc.continuousOn).2
  exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (n a (Ioo_subset_Icc_self ha)))

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.expense_step
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Plan.track_to
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Plan.mass_to
