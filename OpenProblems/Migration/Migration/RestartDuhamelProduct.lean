import Migration.RestartDuhamel
import Mathlib.Analysis.Normed.Ring.InfiniteSum

noncomputable section
namespace MigrationGeometry.RestartDuhamel
variable {h : ℝ}
set_option maxHeartbeats 1000000

private def splitFreq : ℤ×ℤ ≃ ℤ×ℤ where
  toFun z := (z.2,z.1-z.2)
  invFun z := (z.1+z.2,z.1)
  left_inv := by rintro ⟨m,k⟩; exact Prod.ext (show k+(m-k)=m by omega) rfl
  right_inv := by rintro ⟨m,k⟩; exact Prod.ext rfl (show m+k-m=k by omega)

theorem abs_summable (a : Spectrum h) : Summable fun n=>‖a n‖ := by
  simpa using (lp.memℓp a).summable (by norm_num : 0<(1:ENNReal).toReal)

theorem abs_total (a : Spectrum h) : ∑' n, ‖a n‖=‖a‖ := by
  simpa using (lp.norm_eq_tsum_rpow (by norm_num : 0<(1:ENNReal).toReal) a).symm

private theorem grid (a b : Spectrum h) :
    Summable fun p : ℤ×ℤ=>‖a p.2‖*‖b (p.1-p.2)‖ := by
  let f:=fun p:ℤ×ℤ=>‖a p.1‖*‖b p.2‖
  have hf : Summable f := (abs_summable a).mul_of_nonneg (abs_summable b)
    (fun _=>norm_nonneg _) (fun _=>norm_nonneg _)
  change Summable (f ∘ splitFreq)
  exact splitFreq.summable_iff.mpr hf

def productMode (a b : Spectrum h) (n : ℤ) : Path h := ∑' k, a k*b (n-k)

private theorem summable_modes (a b : Spectrum h) (n : ℤ) :
    Summable fun k=> a k*b (n-k) := by
  have hs := (summable_prod_of_nonneg (fun p : ℤ×ℤ=>mul_nonneg (norm_nonneg (a p.2))
    (norm_nonneg (b (p.1-p.2))))).mp (grid a b)
  have hn : Summable fun k=>‖a k*b (n-k)‖ :=
    .of_nonneg_of_le (fun _=>norm_nonneg _) (fun _=>norm_mul_le ..) (hs.1 n)
  exact hn.of_norm

theorem productMode_le (a b : Spectrum h) (n : ℤ) :
    ‖productMode a b n‖≤∑' k, ‖a k‖*‖b (n-k)‖ := by
  have hs := (summable_prod_of_nonneg (fun p : ℤ×ℤ=>mul_nonneg (norm_nonneg (a p.2))
    (norm_nonneg (b (p.1-p.2))))).mp (grid a b)
  have hn : Summable fun k=>‖a k*b (n-k)‖ :=
    .of_nonneg_of_le (fun _=>norm_nonneg _) (fun _=>norm_mul_le ..) (hs.1 n)
  exact (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum (fun _=>norm_mul_le ..) (hs.1 n))

def product (a b : Spectrum h) : Spectrum h := by
  refine ⟨productMode a b,memℓp_gen ?_⟩
  simp only [ENNReal.toReal_one,Real.rpow_one]
  exact Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (productMode_le a b)
    ((summable_prod_of_nonneg (fun p : ℤ×ℤ=>mul_nonneg (norm_nonneg (a p.2))
      (norm_nonneg (b (p.1-p.2))))).mp (grid a b)).2

theorem product_norm (a b : Spectrum h) : ‖product a b‖≤‖a‖*‖b‖ := by
  let f:=fun p:ℤ×ℤ=>‖a p.1‖*‖b p.2‖
  have hs:=grid a b
  have hrows:=(summable_prod_of_nonneg (fun p : ℤ×ℤ=>mul_nonneg (norm_nonneg (a p.2))
    (norm_nonneg (b (p.1-p.2))))).mp hs
  rw [←abs_total,←abs_total a,←abs_total b]
  calc
    _ ≤ ∑' n, ∑' k, ‖a k‖*‖b (n-k)‖ :=
      (abs_summable (product a b)).tsum_le_tsum (productMode_le a b) hrows.2
    _ = ∑' p:ℤ×ℤ, f (splitFreq p) := hs.tsum_prod.symm
    _ = ∑' p:ℤ×ℤ, f p := splitFreq.tsum_eq f
    _ = _ := ((abs_summable a).tsum_mul_tsum (abs_summable b)
      ((abs_summable a).mul_of_nonneg (abs_summable b) (fun _=>norm_nonneg _) (fun _=>norm_nonneg _))).symm

theorem product_change (a b c d : Spectrum h) :
    ‖product a b-product c d‖≤‖a‖*‖b-d‖+‖a-c‖*‖d‖ := by
  have e : product a b-product c d = product a (b-d)+product (a-c) d := by
    apply Subtype.ext; funext n
    change productMode a b n-productMode c d n=productMode a (b-d) n+productMode (a-c) d n
    unfold productMode
    rw [←(summable_modes a b n).tsum_sub (summable_modes c d n),
      ←(summable_modes a (b-d) n).tsum_add (summable_modes (a-c) d n)]
    apply tsum_congr;intro k
    change a k*b (n-k)-c k*d (n-k)=a k*(b (n-k)-d (n-k))+(a k-c k)*d (n-k)
    ring
  rw [e]
  exact (norm_add_le ..).trans (add_le_add (product_norm ..) (product_norm ..))

theorem product_zero : product (0:Spectrum h) 0 = 0 := by
  apply Subtype.ext; funext n
  change (∑' _k:ℤ, (0:Path h)*0)=0
  simp

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.product_norm
