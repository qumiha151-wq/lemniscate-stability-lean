import LengthGrowth.ActualFlow.ShortBudget
import LengthGrowth.ActualFlow.ShortProfile
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! Local time and arclength differentiation on the shooting mesh. -/

noncomputable section
open Set Polynomial
namespace LengthGrowth.RotatingFront.Short.Packed
open Budget

def speed (i : ℕ) : ℤ := if i < 16 then 4 else if i < 24 then 2 else 1

def localTime (i : ℕ) (s : ℝ) : ℝ := (speed i : ℝ) * (s - t i)

theorem speed_bound (i : ℕ) : |speed i| ≤ 4 := by
  unfold speed
  split_ifs <;> norm_num

theorem local_zero (i : ℕ) : localTime i (t i) = 0 := by
  simp [localTime]

theorem local_one (i : ℕ) (hi : i < 64) : localTime i (t (i+1)) = 1 := by
  have hz : speed i * ((tick (i+1) : ℤ) - tick i) = 4 := by
    unfold speed tick
    split_ifs <;> omega
  unfold localTime t
  rw [← sub_div, ← mul_div_assoc, div_eq_iff (by norm_num : (4:ℝ) ≠ 0), one_mul]
  exact_mod_cast hz

theorem local_range {i : ℕ} (hi : i < 64) {s : ℝ} (hs : s ∈ Icc (t i) (t (i+1))) :
    localTime i s ∈ Icc 0 1 := by
  have hv : (0 : ℝ) ≤ speed i := by unfold speed; split_ifs <;> norm_num
  have mono : Monotone (localTime i) :=
    fun _ _ h => mul_le_mul_of_nonneg_left (sub_le_sub_right h _) hv
  exact ⟨(local_zero i).symm.trans_le (mono hs.1), (mono hs.2).trans_eq (local_one i hi)⟩

theorem local_deriv (i : ℕ) (p : Polynomial ℤ) (q s : ℝ) :
    HasDerivAt (fun r => p.eval₂ (Int.castRingHom ℝ) (localTime i r) / q)
      ((C (speed i) * derivative p).eval₂ (Int.castRingHom ℝ) (localTime i s) / q) s := by
  have ht : HasDerivAt (localTime i) (speed i : ℝ) s := by
    unfold localTime
    simpa only [id_eq, mul_one] using!
      ((hasDerivAt_id s).sub_const (t i)).const_mul (speed i : ℝ)
  have hp : HasDerivAt (fun x => p.eval₂ (Int.castRingHom ℝ) x)
      ((derivative p).eval₂ (Int.castRingHom ℝ) (localTime i s)) (localTime i s) := by
    simpa only [eval₂_eq_eval_map, derivative_map] using
      (p.map (Int.castRingHom ℝ)).hasDerivAt (localTime i s)
  rw [eval₂_mul, eval₂_C, Int.coe_castRingHom, mul_comm]
  exact (hp.comp s ht).div_const q

#print axioms speed_bound
#print axioms local_zero
#print axioms local_one
#print axioms local_range
#print axioms local_deriv

end LengthGrowth.RotatingFront.Short.Packed
