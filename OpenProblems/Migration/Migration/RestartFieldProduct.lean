import Migration.RestartRealAngle

noncomputable section
open Set
namespace MigrationGeometry.RestartDuhamel.Field
variable {h : ℝ}

def wave (n : ℤ) (s : ℝ) : ℂ := Complex.exp ((((n:ℝ)*s:ℝ):ℂ)*Complex.I)

theorem norm_wave (n : ℤ) (s : ℝ) : ‖wave n s‖=1 := by
  simp [wave,Complex.norm_exp,Complex.mul_re]

theorem wave_add (m n : ℤ) (s : ℝ) : wave (m+n) s=wave m s*wave n s := by
  unfold wave
  rw [←Complex.exp_add]
  congr 1
  push_cast
  ring

def term (a : Spectrum h) (t : Icc (0:ℝ) h) (s : ℝ) (n : ℤ) := a n t*wave n s

def field (a : Spectrum h) (t : Icc (0:ℝ) h) (s : ℝ) := ∑' n, term a t s n

theorem term_le (a : Spectrum h) (t : Icc (0:ℝ) h) (s : ℝ) (n : ℤ) :
    ‖term a t s n‖≤‖a n‖ := by
  rw [term,norm_mul,norm_wave,mul_one]
  exact (a n).norm_coe_le_norm _

theorem term_summable (a : Spectrum h) (t : Icc (0:ℝ) h) (s : ℝ) :
    Summable fun n=>‖term a t s n‖ :=
  .of_nonneg_of_le (fun _=>norm_nonneg _) (term_le a t s) (abs_summable a)

theorem field_add (a b : Spectrum h) (t : Icc (0:ℝ) h) (s : ℝ) :
    field (a+b) t s=field a t s+field b t s := by
  rw [field,field,field,←(term_summable a t s).of_norm.tsum_add (term_summable b t s).of_norm]
  apply tsum_congr;intro n
  exact add_mul .. 

theorem field_real_smul (r : ℝ) (a : Spectrum h) (t : Icc (0:ℝ) h) (s : ℝ) :
    field (r • a) t s=(r:ℂ)*field a t s := by
  unfold field
  rw [←tsum_mul_left]
  apply tsum_congr;intro n
  exact mul_assoc .. 

theorem product_at (a b : Spectrum h) (t : Icc (0:ℝ) h) (n : ℤ) :
    product a b n t=∑' k:ℤ,a k t*b (n-k) t := by
  have bound (k : ℤ) : ‖a k*b (n-k)‖≤‖a k‖*‖b‖ :=
    (norm_mul_le ..).trans (mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm (by norm_num) b (n-k))
      (norm_nonneg _))
  have hs : Summable fun k:ℤ=>a k*b (n-k) := Summable.of_norm
    (.of_nonneg_of_le (fun _=>norm_nonneg _) bound ((abs_summable a).mul_right _))
  exact ((ContinuousMap.evalCLM ℂ t).hasSum hs.hasSum).tsum_eq.symm

private def split : ℤ×ℤ ≃ ℤ×ℤ where
  toFun p := (p.2,p.1-p.2)
  invFun p := (p.1+p.2,p.1)
  left_inv := by rintro ⟨m,k⟩;exact Prod.ext (show k+(m-k)=m by omega) rfl
  right_inv := by rintro ⟨m,k⟩;exact Prod.ext rfl (show m+k-m=k by omega)

/-- Absolute convergence permits frequency reindexing and evaluation at
every time and spatial point. -/
theorem field_product (a b : Spectrum h) (t : Icc (0:ℝ) h) (s : ℝ) :
    field (product a b) t s=field a t s*field b t s := by
  let F:=fun p:ℤ×ℤ=>term a t s p.1*term b t s p.2
  have hs : Summable F := summable_mul_of_summable_norm (term_summable a t s) (term_summable b t s)
  have hs' : Summable (F ∘ split) := split.summable_iff.mpr hs
  calc
    _ = ∑' n:ℤ,∑' k:ℤ,F (split (n,k)) := by
      apply tsum_congr;intro n
      unfold term
      rw [product_at,←tsum_mul_right]
      apply tsum_congr;intro k
      change (a k t*b (n-k) t)*wave n s=(a k t*wave k s)*(b (n-k) t*wave (n-k) s)
      rw [show wave n s=wave k s*wave (n-k) s by rw [←wave_add];congr 1;omega]
      ring
    _ = ∑' p:ℤ×ℤ,F (split p) := hs'.tsum_prod.symm
    _ = ∑' p:ℤ×ℤ,F p := split.tsum_eq F
    _ = _ := (tsum_mul_tsum_of_summable_norm (term_summable a t s) (term_summable b t s)).symm

end MigrationGeometry.RestartDuhamel.Field
#print axioms MigrationGeometry.RestartDuhamel.Field.field_product
