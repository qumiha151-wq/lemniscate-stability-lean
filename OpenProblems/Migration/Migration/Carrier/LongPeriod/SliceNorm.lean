import Migration.Carrier.LongPeriod.AnnularGap

/-! # Disjoint extraction of inputs costs a fixed weight factor independent of the period -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace LongPeriod
open Frequency Evolution
variable {N r m l q : ℤ} {j k : ℕ}
variable {η ρ : ℝ}
variable {E : Type*} [NormedAddCommGroup E] {f : ℤ → E}

def slice (f : ℤ → E) (i : Band N η) (l : ℤ) := f (i + N*l)

theorem slot_weight (p : 0 < N) (i : Band N η) (l : ℤ) :
    wt l ≤ 2 * weight N (i+N*l) := by
  have e := (band i).1.small
  have w := abs_sub (waveNo N i + l) (waveNo N i)
  rw [add_sub_cancel_left] at w
  rw [wt,weight,waveNo_add,waveNo_mul p]
  linarith [abs_nonneg (waveNo N i + l)]

theorem slice_norm (p : 0 < N) (η : ℝ) (s : OrderSum (weight N) j f) :
    (∀ i : Band N η, OrderSum wt j (slice f i)) ∧
    (∑ i : Band N η, orderNorm wt j (slice f i)) ≤ 2^j * orderNorm (weight N) j f := by
  let G (t : Band N η × ℤ) := wt t.2 ^ j * ‖slice f t.1 t.2‖
  let B (q : ℤ) := 2^j * (weight N q ^ j * ‖f q‖)
  have l : Summable B := s.mul_left _
  have v (q) : 0 ≤ B q := mul_nonneg (by positivity)
    (mul_nonneg (pow_pos (weight_pos _ _) _).le (norm_nonneg _))
  have b (i : Band N η × ℤ) : G i ≤ B (slot i) := by
    have w := pow_le_pow_left₀ (wt_pos _).le (slot_weight p i.1 i.2) j
    rw [mul_pow] at w
    unfold B
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right w (norm_nonneg _)
  have a : Summable G := (l.comp_injective (slot_injective p η)).of_nonneg_of_le
    (fun _ => mul_nonneg (pow_pos (wt_pos _) _).le (norm_nonneg _)) b
  have h := Summable.tsum_le_tsum_of_inj slot (slot_injective p η) (fun q _ => v q) b a l
  rw [a.tsum_prod,tsum_fintype] at h
  unfold B at h
  rw [tsum_mul_left] at h
  exact ⟨a.prod_factor,h⟩

end LongPeriod

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.LongPeriod.slice_norm
#print axioms MigrationGeometry.Carrier.LongPeriod.slot_weight
