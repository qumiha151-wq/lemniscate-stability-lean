import Migration.SlopePart
import Migration.SlopeSum

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
open PhysicalModes GeometricRate Flow ProjectedAngle Evolution HeightWeight HeatBudget
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {P : ℕ → Panel} {k : ℕ → ℝ} {u : ℕ → ℝ → ℝ → ℝ}
  {i j : ℕ} {a s l b : ℝ}

/-- The same primitive occurs on both sides of each join. This gives a
single correction even if the time grid contains many very short cells. -/
theorem Plan.across (p : Plan P k) (d : Wide P k u) (data : UniformData P k u)
    (near : SmallSource P k) (hi : i ≤ j) (hj : j ≤ 453)
    (hs : s ∈ Icc 0 (P i).S) (ha : a ∈ Icc 0 (P j).S) (w : i = j → s ≤ a)
    (prior : Before P (Guarded P (Interior P k u)) j a) :
    Shifted ((P j).traceAt (k i) ((P i).t s) a) ((P i).traceAt (k i) ((P i).t s) s)
      (16*(k i)^2*ledger P k i j + credit (k i) ((P j).t a - (P i).t s)/10^6) := by
  induction j, hi using Nat.le_induction generalizing a with
  | base =>
    have z := p.single_change d data near le_rfl hj hs hs.1 ha.2 (w rfl) (fun _ => le_rfl)
      (fun v hv => prior.prefix_ v ⟨hs.1.trans hv.1.le,hv.2⟩)
    dsimp only at z
    rw [ledger_first]
    apply z.mono
    have c := (credit_mem (k i) (sub_nonneg.mpr (le_refl ((P i).t s)))).1
    linarith only [c]
  | succ j ij ih =>
    have q : Before P (Guarded P (Interior P k u)) j (P j).S :=
      ⟨fun m hm => prior.complete m (by omega),fun v hv =>
        prior.complete j (by omega) v (Ico_subset_Icc_self hv)⟩
    have old := ih (by omega) (P j).final_mem (by intro e; subst j; exact hs.2) q
    have one := p.single_change d data near (Nat.le_succ_of_le ij) hj hs le_rfl
      ha.2 ha.1 (by omega) (fun v hv => prior.prefix_ v ⟨hv.1.le,hv.2⟩)
    have join := p.joins j (by omega)
    rw [join.trace_eq,join.time] at old
    apply (one.trans old).mono
    rw [ledger_next]
    exact le_of_eq (by ring)

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Plan.across
