import Migration.RestartDuhamelExistence

noncomputable section
open Set
namespace MigrationGeometry.RestartDuhamel.Quarter

abbrev Seq (V : Type*) [NormedAddCommGroup V] := lp (fun _ : ℤ => V) 1
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def factor (K : ℝ) (n : ℤ) : ℝ := max 1 ((n:ℝ)^2/K^2)/(1+(n:ℝ)^2)

theorem factor_pos (K : ℝ) (n : ℤ) : 0<factor K n :=
  div_pos (lt_of_lt_of_le zero_lt_one (le_max_left ..)) (by positivity)

private theorem factor_le {K : ℝ} (hk : 1≤K) (n : ℤ) : factor K n≤1 := by
  have k : 1≤K^2 := by nlinarith [sq_nonneg (K-1)]
  apply (div_le_one (by positivity)).mpr
  apply max_le (by nlinarith [sq_nonneg (n:ℝ)])
  exact (div_le_self (sq_nonneg _) k).trans (by linarith)

private theorem inverse_le {K : ℝ} (hk : 1≤K) (n : ℤ) : (factor K n)⁻¹≤1+K^2 := by
  have k : 0<K^2 := by positivity
  let m := max 1 ((n:ℝ)^2/K^2)
  have a : 1≤m := le_max_left ..
  have b : (n:ℝ)^2≤m*K^2 := (div_le_iff₀ k).mp (le_max_right ..)
  change (m/(1+(n:ℝ)^2))⁻¹≤_
  rw [inv_div]
  apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one a)).mpr
  nlinarith only [a,b]

omit [NormedSpace ℝ V] in
private theorem sum_norm (x : Seq V) : Summable (fun n => ‖x n‖) := by
  simpa using (lp.memℓp x).summable (by norm_num : 0<(1:ENNReal).toReal)

omit [NormedSpace ℝ V] in
theorem total (x : Seq V) : ∑' n, ‖x n‖=‖x‖ := by
  simpa using (lp.norm_eq_tsum_rpow (by norm_num : 0<(1:ENNReal).toReal) x).symm

private def diagonal (w : ℤ → ℝ) (C : ℝ) (bound : ∀n,|w n|≤C) (x : Seq V) : Seq V := by
  refine ⟨fun n => w n • x n,memℓp_gen ?_⟩
  simp only [ENNReal.toReal_one,Real.rpow_one]
  apply Summable.of_nonneg_of_le (fun n => norm_nonneg _) _ ((sum_norm x).mul_left C)
  intro n
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (bound n) (norm_nonneg _)

def encode {K : ℝ} (hk : 1≤K) (x : Seq V) : Seq V :=
  diagonal (factor K) 1 (fun n => by rw [abs_of_pos (factor_pos K n)]; exact factor_le hk n) x

def decode {K : ℝ} (hk : 1≤K) (x : Seq V) : Seq V :=
  diagonal (fun n => (factor K n)⁻¹) (1+K^2)
    (fun n => by rw [abs_of_pos (inv_pos.mpr (factor_pos K n))]; exact inverse_le hk n) x

theorem encode_apply {K : ℝ} (hk : 1≤K) (x : Seq V) (n : ℤ) :
    encode hk x n=factor K n • x n := rfl

theorem encode_decode {K : ℝ} (hk : 1≤K) (x : Seq V) : encode hk (decode hk x)=x := by
  apply Subtype.ext
  funext n
  change factor K n • ((factor K n)⁻¹ • x n)=x n
  rw [smul_smul,mul_inv_cancel₀ (factor_pos K n).ne',one_smul]

theorem decode_encode {K : ℝ} (hk : 1≤K) (x : Seq V) : decode hk (encode hk x)=x := by
  apply Subtype.ext
  funext n
  change (factor K n)⁻¹ • (factor K n • x n)=x n
  rw [smul_smul,inv_mul_cancel₀ (factor_pos K n).ne',one_smul]

theorem encode_sub {K : ℝ} (hk : 1≤K) (x y : Seq V) :
    encode hk (x-y)=encode hk x-encode hk y := by
  apply Subtype.ext
  funext n
  exact smul_sub (factor K n) (x n) (y n)

theorem encode_norm {K : ℝ} (hk : 1≤K) (x : Seq V) :
    ‖encode hk x‖=∑' n, factor K n*‖x n‖ := by
  rw [←total]
  apply tsum_congr
  intro n
  rw [encode_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (factor_pos K n)]

def slice {h : ℝ} (x : Spectrum h) (t : Icc (0:ℝ) h) : Data := by
  refine ⟨fun n => x n t,memℓp_gen ?_⟩
  simp only [ENNReal.toReal_one,Real.rpow_one]
  exact Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => (x n).norm_coe_le_norm t) (abs_summable x)

theorem slice_error {h K : ℝ} (hk : 1≤K) (x y : Spectrum h) (t : Icc (0:ℝ) h) :
    ‖encode hk (slice x t-slice y t)‖≤‖encode hk (x-y)‖ := by
  rw [←total,←total]
  apply (sum_norm _).tsum_le_tsum _ (sum_norm _)
  intro n
  exact (encode hk (x-y) n).norm_coe_le_norm t

theorem heat_error {h K : ℝ} (hk : 1≤K) (d e : Data) :
    ‖encode hk (heat h d-heat h e)‖≤‖encode hk (d-e)‖ := by
  have eq : encode hk (heat h d-heat h e)=heat h (encode hk (d-e)) := by
    apply Subtype.ext
    funext n
    apply ContinuousMap.ext
    intro t
    change factor K n • ((_ : ℂ)*d n-_*e n)=_*(factor K n • (d n-e n))
    simp only [Complex.real_smul]
    ring
  rw [eq]
  exact heat_norm h _

end MigrationGeometry.RestartDuhamel.Quarter
#print axioms MigrationGeometry.RestartDuhamel.Quarter.slice_error
#print axioms MigrationGeometry.RestartDuhamel.Quarter.heat_error
