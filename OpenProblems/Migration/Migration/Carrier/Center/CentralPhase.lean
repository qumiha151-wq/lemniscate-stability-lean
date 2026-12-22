import Migration.Carrier.Center.ScaledRestriction

/-! # Control the physical phase error directly on a smoothed zero-phase solution -/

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
variable [NormedSpace ℂ E]
variable [CompleteSpace E]

theorem row_error (s : Scales N R η) (d : j+4 ≤ k) (a : Mixed wt 0 wt (j+3) x) (m : ℤ) :
    OrderSum wt j (error N 0 (scale (taper R k) x) m) ∧
    weight N m ^ j * orderNorm wt j (error N 0 (scale (taper R k) x) m) ≤
      η * mom shiftKernel j * (wt m ^ 0 * orderNorm wt (j+3) (x m)) := by
  have p : |waveNo N 0| ≤ 1 := by simp [waveNo]
  obtain ⟨e,o⟩ := order_scale _ (taper_pos R k m).le (a.row m)
  obtain ⟨b,u⟩ := diff_bound p (waveNo N m) e
  refine ⟨b,(mul_le_mul_of_nonneg_left u (pow_pos (weight_pos _ _) _).le).trans ?_⟩
  rw [o,pow_zero,one_mul]
  have t := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (s.phase_error d m) (shift_major j).nonneg)
    (norm_nn (fun i => (wt_pos i).le) (j+3) (x m))
  exact (show _ = _ by ring).le.trans t

theorem central_error (s : Scales N R η) (d : j+4 ≤ k) (a : Mixed wt 0 wt (j+3) x) :
    OrderSum (weight N) j (fold N 0 (error N 0 (scale (taper R k) x))) ∧
    orderNorm (weight N) j (fold N 0 (error N 0 (scale (taper R k) x))) ≤
      η * mom shiftKernel j * mixedNorm wt 0 wt (j+3) x := by
  have e := a.total.hasSum.mul_left (η * mom shiftKernel j)
  have z := e.summable.of_nonneg_of_le (fun _ => mul_nonneg (pow_pos (weight_pos _ _) _).le
    (norm_nn (fun i => (wt_pos i).le) _ _)) (fun i => (row_error s d a i).2)
  obtain ⟨v,l⟩ := narrow s.period (j := j)
    (x := error N 0 (scale (taper R k) x)) ⟨fun i => (row_error s d a i).1,z⟩
  exact ⟨v,l.trans (hasSum_le (fun i => (row_error s d a i).2) z.hasSum e)⟩

end Center

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Center.row_error
#print axioms MigrationGeometry.Carrier.Center.central_error
