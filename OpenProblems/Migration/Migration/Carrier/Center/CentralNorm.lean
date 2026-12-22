import Migration.Carrier.Center.CentralSize

/-! # The low-frequency unfolding has a uniform bound in unweighted slow norm -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Center
open Frequency Evolution LongPeriod
variable {N R m i r l q : ℤ} {j k : ℕ} {η : ℝ}
variable {E : Type*} [NormedAddCommGroup E] {f : ℤ → E} {x : ℤ → ℤ → E}

theorem low_total (p : 0 < N) (u : η ≤ 1/2) (s : OrderSum (weight N) j f) :
    HasSum (fun t : ℤ × ℤ => wt t.2 ^ j * ‖low η N f t.1 t.2‖)
      (∑' q, cost N η j f q) := by
  let V (t : ℤ × ℤ) := wt t.2 ^ j * ‖low η N f (slow N 0 t.1 t.2) t.2‖
  have a (q) := cost_row p u j f q
  have w : Summable V := by
    apply (summable_prod_of_nonneg (fun t => mul_nonneg (pow_pos (wt_pos _) _).le
      (norm_nonneg _))).mpr
    exact ⟨fun q => (a q).summable,(cost_sum p η s).1.congr fun q => (a q).tsum_eq.symm⟩
  apply (reindex N 0).symm.hasSum_iff.mp
  have e := (w.hasSum.prod_fiberwise a).unique (cost_sum p η s).1.hasSum
  exact (e ▸ w.hasSum : HasSum V _)

theorem low_norm (p : 0 < N) (u : η ≤ 1/2) (s : OrderSum (weight N) j f) :
    Mixed wt 0 wt j (low η N f) ∧
    mixedNorm wt 0 wt j (low η N f) ≤ 2^j * orderNorm (weight N) j f := by
  have l := low_total p u s
  have a : Mixed wt 0 wt j (low η N f) := by
    apply (mixed_iff wt_pos wt_pos).mpr
    simpa only [pow_zero,one_mul] using l.summable
  have v := weighted_sum a
  simp only [pow_zero,one_mul] at v
  exact ⟨a,(v.unique l).le.trans (cost_sum p η s).2⟩

end Center

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Center.low_total
#print axioms MigrationGeometry.Carrier.Center.low_norm
