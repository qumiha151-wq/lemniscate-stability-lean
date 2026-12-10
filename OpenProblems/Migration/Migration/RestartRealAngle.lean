import Migration.RestartRealOrbit

noncomputable section
open Set
open scoped ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.AngularReality
variable {h : ℝ}

/-- The n-th term of the physical angle series with its two-derivative weight removed. -/
def angleTerm (x : Spectrum h) (t : Icc (0:ℝ) h) (s : ℝ) (n : ℤ) : ℂ :=
  (x n t / ((1+(n:ℝ)^2:ℝ):ℂ)) * Complex.exp ((((n:ℝ)*s:ℝ):ℂ)*Complex.I)

private theorem angleTerm_le (x : Spectrum h) (t : Icc (0:ℝ) h) (s : ℝ) (n : ℤ) :
    ‖angleTerm x t s n‖≤‖x n‖ := by
  unfold angleTerm
  rw [norm_mul,norm_div,Complex.norm_exp,Complex.mul_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,
    sub_zero,Real.exp_zero,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0≤1+(n:ℝ)^2)]
  exact (div_le_self (norm_nonneg _) (by nlinarith [sq_nonneg (n:ℝ)] : 1≤1+(n:ℝ)^2)).trans
    ((x n).norm_coe_le_norm t)

/-- The unweighted Fourier reconstruction converges absolutely, uniformly
in its pointwise majorant on the whole launch interval and spatial circle. -/
theorem angle_absolutely_summable (x : Spectrum h) (t : Icc (0:ℝ) h) (s : ℝ) :
    Summable (fun n=>‖angleTerm x t s n‖) :=
  .of_nonneg_of_le (fun _=>norm_nonneg _) (angleTerm_le x t s) (abs_summable x)

def reconstructedAngle (x : Spectrum h) (t : Icc (0:ℝ) h) (s : ℝ) : ℂ :=
  ∑' n,angleTerm x t s n

theorem reconstructedAngle_im_zero (x : Spectrum h)
    (symm : ∀(n:ℤ)(t:Icc (0:ℝ) h),conj (x (-n) t)=x n t)
    (t : Icc (0:ℝ) h) (s : ℝ) : (reconstructedAngle x t s).im=0 := by
  apply Complex.conj_eq_iff_im.mp
  let e : ℤ ≃ ℤ := ⟨Neg.neg,Neg.neg,neg_neg,neg_neg⟩
  change star (∑' n,angleTerm x t s n)=∑' n,angleTerm x t s n
  rw [tsum_star,←e.tsum_eq (fun n=>star (angleTerm x t s n))]
  apply tsum_congr;intro n
  change conj (angleTerm x t s (-n))=angleTerm x t s n
  unfold angleTerm
  rw [map_mul,map_div₀,symm,←Complex.exp_conj]
  simp

end MigrationGeometry.RestartDuhamel.AngularReality
#print axioms MigrationGeometry.RestartDuhamel.AngularReality.reconstructedAngle_im_zero
