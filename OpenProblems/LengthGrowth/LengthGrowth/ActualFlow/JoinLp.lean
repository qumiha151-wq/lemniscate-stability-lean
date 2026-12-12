import LengthGrowth.ActualFlow.JoinSymbol
import LengthGrowth.ActualFlow.JoinSum
import LengthGrowth.ActualFlow.JoinReflect

/-! The product jet by the moving cutoff as bounded maps into positive-time L². -/

noncomputable section
open MeasureTheory
namespace LengthGrowth.RotatingFront.Rows.Join

set_option maxHeartbeats 750000

/-- The entry of the Leibniz matrix is zero for j > i. -/
def cutCoeff (L x : ℝ) (i j : Fin 5) : ℝ :=
  (Nat.choose i.val j.val : ℝ) * iteratedDeriv (i.val - j.val) (cutoff L) x

theorem cutJet_linear (L x : ℝ) (p : Fin 5 → ℂ) (i : Fin 5) :
    cutJet L x p i = ∑ j : Fin 5, (cutCoeff L x i j : ℂ) * p j := by
  fin_cases i <;> norm_num [cutJet, Fin.sum_univ_succ, cutCoeff, cjet, Nat.choose] <;> ring!

theorem cutCoeff_cont {L : ℝ → ℝ} (hc : Continuous L) (hL : ∀ t, 1 ≤ L t) (i j : Fin 5) :
    Continuous (fun p : ℝ × ℝ => cutCoeff (L p.1) p.2 i j) :=
  continuous_const.mul (cutoff_deriv_cont hc hL (i.val - j.val))

theorem cutCoeff_bound {L : ℝ} (hL : 1 ≤ L) (x : ℝ) (i j : Fin 5) :
    |cutCoeff L x i j| ≤ 6 * bound := by
  have hn : i.val - j.val ≤ 4 :=
    (Nat.sub_le _ _).trans (Nat.le_of_lt_succ i.isLt)
  have hc : ∀ i j : Fin 5, Nat.choose i.val j.val ≤ 6 := by decide
  have hc' : (Nat.choose i.val j.val : ℝ) ≤ 6 := by exact_mod_cast hc i j
  rw [cutCoeff, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  apply mul_le_mul hc' _ (abs_nonneg _) (by norm_num)
  exact (cutoff_bound hL x hn).trans
    (div_le_self bound_nonneg (one_le_pow₀ hL))

structure Localized (L : ℝ → ℝ) (V : Submodule ℂ Jet) where
  T : Fin 5 → Time V →L[ℂ] Forcing
  bound : ∀ i, ‖T i‖ ≤ 40 * Join.bound
  formula : ∀ i (p : Time V), ∀ᵐ t ∂half, ⇑(T i p t) =ᵐ[half]
    fun x => cutJet (L t) x (fun j => (p t).val j x) i

theorem localized (V : Submodule ℂ Jet) {L : ℝ → ℝ} (hc : Continuous L)
    (hL : ∀ t, 1 ≤ L t) : Nonempty (Localized L V) := by
  choose T hn he using fun i : Fin 5 =>
    jet_mult V (fun t x => cutCoeff (L t) x i) (cutCoeff_cont hc hL i)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) bound_nonneg)
      (fun t x => cutCoeff_bound (hL t) x i)
  refine ⟨T, fun i => (hn i).trans ?_, fun i p => ?_⟩
  · linarith [bound_nonneg]
  · simp_rw [cutJet_linear]
    exact he i p

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.cutJet_linear
#print axioms LengthGrowth.RotatingFront.Rows.Join.cutCoeff_bound
#print axioms LengthGrowth.RotatingFront.Rows.Join.localized

