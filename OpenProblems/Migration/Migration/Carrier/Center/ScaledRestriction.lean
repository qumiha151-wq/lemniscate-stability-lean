import Migration.Carrier.Center.ScaledNorms

/-! # Lossless restriction with the physical slow weight at zero phase -/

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
variable [CompleteSpace E]

theorem narrow (p : 0 < N) (s : Mixed (weight N) j wt j x) :
    OrderSum (weight N) j (fold N 0 x) ∧
    orderNorm (weight N) j (fold N 0 x) ≤ mixedNorm (weight N) j wt j x := by
  let u (l q) := x (slow N 0 q l) l
  have b := s.flip (weight_pos N) wt_pos
  have a (l) : OrderSum (weight N) j (u l) ∧
      orderNorm (weight N) j (u l) ≤ wt l ^ j * orderNorm (weight N) j (Function.swap x l) := by
    apply shifted_control (long_weight N) (b.row l) (N*l)
    intro q
    have t : weight N q ≤ wt l * weight N (q-N*l) := by
      have e : weight N (N*l) = wt l := by rw [weight,waveNo_mul p]; rfl
      simpa only [e,add_sub_cancel] using weight_add N (N*l) (q-N*l)
    have e := pow_le_pow_left₀ (weight_pos N q).le t j
    rw [mul_pow] at e
    unfold u
    rw [slow_zero,← mul_assoc]
    exact mul_le_mul_of_nonneg_right e (norm_nonneg _)
  obtain ⟨_,r,z⟩ := series_control (long_weight N) b.total a
  exact ⟨r,z.trans_eq (s.flip_norm (weight_pos N) wt_pos)⟩

omit [CompleteSpace E] in
theorem forget (s : Mixed (weight N) k wt j x) :
    Mixed wt 0 wt j x := by
  have e (m) : wt m^0 * orderNorm wt j (x m) ≤ weight N m^k * orderNorm wt j (x m) := by
    rw [pow_zero]
    exact mul_le_mul_of_nonneg_right (one_le_pow₀ (weight_one _ _))
      (norm_nn (fun i => (wt_pos i).le) _ _)
  exact ⟨s.row,s.total.of_nonneg_of_le
    (fun i => mul_nonneg (pow_pos (wt_pos _) _).le
      (norm_nn (fun i => (wt_pos i).le) _ _)) e⟩

end Center

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Center.narrow
#print axioms MigrationGeometry.Carrier.Center.forget
