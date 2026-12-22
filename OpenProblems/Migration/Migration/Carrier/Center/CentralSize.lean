import Migration.Carrier.Center.CentralInput

/-! # Use the unique fast index to control the norm of the unfolded central data -/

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

theorem central_weight (p : 0 < N) (q : ℤ) :
    wt (nearest N q) ≤ 2 * weight N q := by
  have w := (centered p q).small
  rw [residueNo,waveNo_sub,waveNo_mul p] at w
  have d := abs_sub (waveNo N q) (waveNo N q-nearest N q)
  rw [sub_sub_cancel] at d
  rw [wt,weight]
  linarith [abs_nonneg (waveNo N q)]

def cost (N : ℤ) (η : ℝ) (j : ℕ) (f : ℤ → E) (q : ℤ) :=
  wt (nearest N q)^j * ‖f q - high N η f q‖

theorem cost_sum (p : 0 < N) (η : ℝ) (s : OrderSum (weight N) j f) :
    Summable (cost N η j f) ∧ (∑' q, cost N η j f q) ≤ 2^j * orderNorm (weight N) j f := by
  have b (q) : cost N η j f q ≤ 2^j * (weight N q^j*‖f q‖) := by
    have w : ‖f q - high N η f q‖ ≤ ‖f q‖ := by
      unfold high
      split
      · rw [sub_self,norm_zero]
        exact norm_nonneg _
      rw [sub_zero]
    have l := pow_le_pow_left₀ (wt_pos _).le (central_weight p q) j
    rw [mul_pow] at l
    rw [← mul_assoc]
    exact mul_le_mul l w (norm_nonneg _) (by have := weight_pos N q; positivity)
  have t := s.hasSum.mul_left ((2:ℝ)^j)
  have u := t.summable.of_nonneg_of_le
    (fun i => mul_nonneg (pow_pos (wt_pos _) _).le (norm_nonneg _)) b
  exact ⟨u,hasSum_le b u.hasSum t⟩

theorem cost_row (p : 0 < N) (u : η ≤ 1/2) (j : ℕ) (f : ℤ → E) (q : ℤ) :
    HasSum (fun l => wt l ^ j * ‖low η N f (slow N 0 q l) l‖) (cost N η j f q) := by
  apply (hasSum_ite_eq (nearest N q) _).congr_fun
  intro l
  rw [low_at p u]
  split
  · subst l; rfl
  rw [norm_zero,mul_zero]

end Center

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Center.cost_sum
#print axioms MigrationGeometry.Carrier.Center.cost_row
