import LengthGrowth.ActualFlow.ReadBudget

/-! Lift a five-row spatial inequality to a weighted time budget.
Only the five majorants require time measurability. -/

noncomputable section
open MeasureTheory Set Filter
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 850000

namespace sourceBudget
variable {R w η A B C D G : ℝ} {f g : ℝ → ℝ → ℝ}

theorem five_rows {r : ℝ → ℝ} {U : ℝ → Fin 5 → ℝ → ℝ}
    (hr : ∀ t, |r t| ≤ A)
    (hs : ∀ᵐ t ∂half,
      (∫ x in Ioc (0:ℝ) (lengthAt R w t), (f t x)^2) ≤
        100 * G^2 * (r t)^2 * ∑ i : Fin 5, (endNorm (lengthAt R w t) (U t i))^2)
    (he : ∀ i : Fin 5,
      Integrable (fun t => (Real.exp (η*t) * endNorm (lengthAt R w t) (U t i))^2) half ∧
      (∫ t, (Real.exp (η*t) * endNorm (lengthAt R w t) (U t i))^2 ∂half) ≤ B^2) :
    sourceBudget R w η f (Real.sqrt (500 * (G*A*B)^2)) := by
  let Z (i : Fin 5) (t : ℝ) := (Real.exp (η*t) * endNorm (lengthAt R w t) (U t i))^2
  have hi (i : Fin 5) (_ : i ∈ Finset.univ) : Integrable (Z i) half := (he i).1
  refine ⟨fun t => 100 * G^2 * A^2 * ∑ i : Fin 5, Z i t,
    (integrable_finsetSum Finset.univ hi).const_mul _,?_,?_⟩
  · rw [integral_const_mul,integral_finsetSum Finset.univ hi,Real.sq_sqrt (by positivity)]
    have h : (∑ i : Fin 5, ∫ t, Z i t ∂half) ≤ ∑ _ : Fin 5, B^2 :=
      Finset.sum_le_sum fun i _ => (he i).2
    refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 100 * G^2 * A^2)).trans_eq ?_
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    ring
  filter_upwards [hs] with t ht
  have hn : (endNorm (lengthAt R w t) (f t))^2 =
      ∫ x in Ioc (0:ℝ) (lengthAt R w t), (f t x)^2 :=
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  have hu : (r t)^2 ≤ A^2 := by
    rw [← sq_abs (r t)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hr t) 2
  have hx : (∑ i : Fin 5, Z i t) = (Real.exp (η*t))^2 *
      ∑ i : Fin 5, (endNorm (lengthAt R w t) (U t i))^2 := by
    simp only [Z,mul_pow,Finset.mul_sum]
  rw [mul_pow,hn,hx]
  refine (mul_le_mul_of_nonneg_left ht (sq_nonneg _)).trans ?_
  have hu' := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 100 * G^2)
  have hh := mul_le_mul_of_nonneg_right hu' (show 0 ≤
    ∑ i : Fin 5, (endNorm (lengthAt R w t) (U t i))^2 from
      Finset.sum_nonneg fun _ _ => sq_nonneg _)
  exact (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans_eq (by ring)

theorem five_single (h : sourceBudget R w η f (Real.sqrt (500 * (G*A*B)^2)))
    (hG : 0 ≤ G) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    sourceBudget R w η f (32*G*A*B) := by
  refine h.mono (Real.sqrt_nonneg _) (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
  linarith only [sq_nonneg (G*A*B)]

theorem five_diff
    (h : sourceBudget R w η f (Real.sqrt (500 * (G*A*B)^2)))
    (k : sourceBudget R w η g (Real.sqrt (500 * (G*C*D)^2)))
    (hf : ∀ᵐ t ∂half, MemLp (f t) 2 (endMeasure (lengthAt R w t)))
    (hg : ∀ᵐ t ∂half, MemLp (g t) 2 (endMeasure (lengthAt R w t)))
    (hG : 0 ≤ G) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D) :
    sourceBudget R w η (f-g) (32*G*(A*B+C*D)) := by
  refine (h.sub k hf hg).mono (Real.sqrt_nonneg _) (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
  rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  linarith only [sq_nonneg (G*A*B),sq_nonneg (G*C*D),
    show 0 ≤ G^2*A*B*C*D by positivity]

end sourceBudget
#print axioms sourceBudget.five_rows
#print axioms sourceBudget.five_single
#print axioms sourceBudget.five_diff
end LengthGrowth.RotatingFront.Rows.Join
