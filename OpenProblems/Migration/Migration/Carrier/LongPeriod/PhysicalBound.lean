import Migration.Carrier.LongPeriod.PhysicalKernel

/-! # The Jacobi operator on arbitrary physical inputs with a constant independent of the period -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace LongPeriod
open Frequency Evolution
variable {N r m l q : ℤ} {j k : ℕ}
  {E : Type*} [NormedAddCommGroup E] {x : ℤ → ℤ → E}
variable {f : ℤ → E}
variable [NormedSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem row_action (p : 0 < N) (j : ℕ) (q t : ℤ) (y : E) :
    weight N q ^ j * ‖row (waveNo N q) t • y‖ ≤
      wt t ^ j * stencil t * (weight N (q-N*t)^(j+4) * ‖y‖) := by
  have a : weight N q ≤ wt t * weight N (q-N*t) := by
    have z : weight N (N*t) = wt t := by rw [weight,waveNo_mul p]; rfl
    simpa only [z,add_sub_cancel] using weight_add N (N*t) (q-N*t)
  have b : ‖row (waveNo N q) t‖ ≤ stencil t * weight N (q-N*t)^4 := by
    rw [weight,waveNo_sub,waveNo_mul p]
    exact row_size _ _
  rw [norm_smul]
  have d := mul_le_mul (pow_le_pow_left₀ (weight_pos _ _).le a j)
    (mul_le_mul_of_nonneg_right b (norm_nonneg y)) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (pow_nonneg (mul_nonneg (wt_pos _).le (weight_pos _ _).le) _)
  exact d.trans_eq (by ring)

theorem physical_bound (p : 0 < N) (s : OrderSum (weight N) (j+4) f) :
    (∀ q, HasSum (fun t => row (waveNo N q) t • f (q-N*t)) (physical N f q)) ∧
    OrderSum (weight N) j (physical N f) ∧
    orderNorm (weight N) j (physical N f) ≤ mom stencil j * orderNorm (weight N) (j+4) f := by
  let x (t q) := row (waveNo N q) t • f (q-N*t)
  obtain ⟨u,v,w⟩ := series_control (x := x) (j := j) (long_weight N)
    ((stencil_rapid.summable j).mul_right (orderNorm (weight N) (j+4) f))
    (fun t => shifted_control (long_weight N) s (N*t) (fun q => row_action p j q t _))
  rw [tsum_mul_right] at w
  exact ⟨fun _ => (u _).hasSum,v,w⟩

end LongPeriod

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.LongPeriod.physical_bound
#print axioms MigrationGeometry.Carrier.LongPeriod.row_action
