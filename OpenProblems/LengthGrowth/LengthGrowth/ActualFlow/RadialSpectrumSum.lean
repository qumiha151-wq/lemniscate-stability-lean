import LengthGrowth.ActualFlow.RadialGroupedProduct
import LengthGrowth.ActualFlow.RadialInitialLength

noncomputable section
namespace LengthGrowth.RadialWiener

/-- Absolute sum of Fourier spectra obeys the weighted triangle inequality
after exchanging the infinite spatial frequency and expansion indices. -/
theorem weighted_spectrum_sum {α ι : Type*} (w : ι → ℝ) (w1 : ∀ n, 1 ≤ w n)
    (c : α → ι → ℂ) (row : ∀ j, Summable (fun n => w n*‖c j n‖))
    (allRows : Summable (fun j => ∑'n,w n*‖c j n‖)) :
    (∀ n,Summable (fun j => ‖c j n‖)) ∧
    Summable (fun n => w n*‖∑'j,c j n‖) ∧
    (∑'n,w n*‖∑'j,c j n‖) ≤ ∑'j,∑'n,w n*‖c j n‖ := by
  let F := fun z : α×ι => w z.2*‖c z.1 z.2‖
  have wp (n) := zero_le_one.trans (w1 n)
  have fp (z : α×ι) : 0 ≤ F z := mul_nonneg (wp _) (norm_nonneg _)
  have sf : Summable F := (summable_prod_of_nonneg fp).mpr ⟨row,allRows⟩
  have ss := sf.prod_symm
  obtain ⟨sumInner,sumOuter⟩ := (summable_prod_of_nonneg (fun z : ι×α => fp z.swap)).mp ss
  have plain (n) : Summable (fun j => ‖c j n‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun j => le_mul_of_one_le_left (norm_nonneg _) (w1 n)) (sumInner n)
  have bound (n) : w n*‖∑'j,c j n‖ ≤ ∑'j,w n*‖c j n‖ := by
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (plain n)) (wp n)
  have total : Summable (fun n => w n*‖∑'j,c j n‖) :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (wp _) (norm_nonneg _)) bound sumOuter
  refine ⟨plain,total,(total.tsum_le_tsum bound sumOuter).trans_eq ?_⟩
  calc
    _ = ∑' z : ι×α, F z.swap := ss.tsum_prod.symm
    _ = ∑' z : α×ι, F z := (Equiv.prodComm ι α).tsum_eq F
    _ = _ := sf.tsum_prod

end LengthGrowth.RadialWiener
#print axioms LengthGrowth.RadialWiener.weighted_spectrum_sum
