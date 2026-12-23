import Migration.Carrier.TimeFourier.FastSpectrum

/-! # Logarithmic mass and a two-case convolution estimate for all three Fourier envelopes -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace TimeAlgebra

section
open TimeFourier
variable {k j ℓ : ℕ} {N ξ η x y : ℝ}

def primitive (N x : ℝ) := N^2 / (N^2-1) * log ((1+x)/(N^2+x))

theorem primitive_deriv (n : 2≤N) (u : 0≤x) :
    HasDerivAt (primitive N) (envelope 1 N x) x := by
  have p : 0<N := by linarith
  have v : 0<N^2-1 := by nlinarith
  have b : 0 < N^2+x := by positivity
  have d := ((hasDerivAt_id' x).const_add 1).div
    ((hasDerivAt_id' x).const_add (N^2)) b.ne'
  apply ((d.log (by rw [Pi.div_apply]; positivity)).const_mul (N^2/(N^2-1))).congr_deriv
  rw [Pi.div_apply,envelope,scale,abs_of_nonneg u,pow_one]
  field_simp
  ring

theorem primitive_limit (n : 2≤N) : Tendsto (primitive N) atTop (𝓝 0) := by
  have u := (tendsto_const_nhds (x:=1-N^2)).div_atTop
    (tendsto_atTop_add_const_left atTop (N^2) tendsto_id)
  have h : Tendsto (fun x => (1+x)/(N^2+x)) atTop (𝓝 1) := by
    apply (show Tendsto (fun x => 1+(1-N^2)/(N^2+x)) atTop (𝓝 1) from by
      simpa using u.const_add (1:ℝ)).congr'
    filter_upwards [eventually_gt_atTop 0] with x hx
    have p : 0<N := by linarith
    field_simp
    ring
  unfold primitive
  simpa only [log_one,mul_zero] using
    (h.log one_ne_zero).const_mul (N^2/(N^2-1))

theorem integral_one (n : 2≤N) :
    (∫ x, envelope 1 N x) = 2 * (N^2/(N^2-1) * (2*log N)) := by
  have e : (fun x => envelope 1 N |x|) = envelope 1 N := by
    funext x
    simp only [envelope,scale,abs_abs]
  have u := integral_comp_abs (f:=envelope 1 N)
  rw [e,integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun x h => primitive_deriv n (mem_Ici.mp h)) (envelope_integrable n le_rfl).integrableOn
      (primitive_limit n)] at u
  simpa [primitive,log_pow] using u

end

/-! ## A logarithmic mass bound and useful normalizations of the weights -/

section
open TimeFourier
variable {k j ℓ : ℕ} {N ξ η x y : ℝ}

theorem mass (n : 2≤N) (l : 1≤k) :
    (∫ ξ, envelope k N ξ) ≤ 8 * log N := by
  have p : 1≤N := by linarith
  have v : 0<N^2-1 := by nlinarith
  apply le_trans (integral_mono (envelope_integrable n l) (envelope_integrable n le_rfl)
    (show envelope k N ≤ envelope 1 N from fun ξ => by
      have := scale_pos N ξ
      unfold envelope
      gcongr
      exact scale_ge _ _))
  rw [integral_one n]
  have h : N^2/(N^2-1) ≤ 2 := by rw [div_le_iff₀ v]; nlinarith
  linarith only [mul_le_mul_of_nonneg_right h (log_nonneg p)]

def weight (ℓ k : ℕ) (N ξ : ℝ) := μ ξ ^ ℓ * envelope k N ξ

theorem weight_zero (k : ℕ) (N ξ : ℝ) : weight 0 k N ξ = envelope k N ξ := by
  rw [weight,pow_zero,one_mul]

theorem weight_pos (ℓ k : ℕ) (N ξ : ℝ) : 0 < weight ℓ k N ξ :=
  mul_pos (pow_pos (μ_pos _) _) (envelope_pos _ _ _)

theorem weight_inv (h : ℓ≤2) (k : ℕ) (N ξ : ℝ) :
    weight ℓ k N ξ = 1 / (μ ξ^(2-ℓ) * scale N ξ^k) := by
  have p := μ_pos ξ
  have v := scale_pos N ξ
  rw [weight,envelope,←μ_sq,←mul_div_assoc,mul_one,div_eq_div_iff (by positivity) (by positivity),
    one_mul,←mul_assoc,←pow_add,Nat.add_sub_of_le h]

theorem weight_le_one (h : ℓ≤2) (k : ℕ) (N ξ : ℝ) : weight ℓ k N ξ ≤ 1 := by
  have u : 1 ≤ μ ξ := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (abs_nonneg _))
  rw [weight_inv h,one_div]
  exact inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ u) (one_le_pow₀ (scale_ge _ _)))

theorem weight_cont (ℓ k : ℕ) (N : ℝ) : Continuous (weight ℓ k N) := by
  have s : Continuous (scale N) := by unfold scale; fun_prop
  have d : Continuous (envelope k N) := by
    unfold envelope
    exact continuous_const.div ((continuous_const.add continuous_id.abs).mul (s.pow _))
      (fun x => mul_ne_zero (by positivity) (pow_ne_zero _ (scale_pos _ _).ne'))
  exact ((show Continuous μ from by unfold μ; fun_prop).pow ℓ).mul d

end

/-! ## Control of a weighted factor carrying at least half the output frequency -/

section
open TimeFourier
variable {k j ℓ : ℕ} {N ξ η x y : ℝ}

theorem weight_integrable (n : 2≤N) (l : 2≤k) (h : ℓ≤2) :
    Integrable (weight ℓ k N) := by
  apply ((envelope_integrable n (k:=k-1) (by omega)).const_mul (N^2)).mono'
    (weight_cont ℓ k N).aestronglyMeasurable
  refine Eventually.of_forall fun ξ => ?_
  have u : 1 ≤ μ ξ := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (abs_nonneg _))
  have z : μ ξ ^ ℓ ≤ N^2 * scale N ξ :=
    (pow_le_pow_right₀ u h).trans (by rw [μ_sq]; exact scale_sq n ξ)
  rw [Real.norm_eq_abs,abs_of_pos (weight_pos _ _ _ _),weight]
  apply (mul_le_mul_of_nonneg_right z (envelope_pos _ _ _).le).trans_eq
  have := scale_pos N ξ
  unfold envelope
  rw [show scale N ξ ^ k = scale N ξ ^ (k-1) * scale N ξ by rw [←pow_succ]; congr; omega]
  field_simp

theorem scale_double (r : |x| ≤ 2 * |y|) (N : ℝ) : scale N x ≤ 2 * scale N y := by
  unfold scale
  have u := div_le_div_of_nonneg_right r (sq_nonneg N)
  rw [mul_div_assoc] at u
  linarith

theorem mu_double (r : |x| ≤ 2 * |y|) : μ x ≤ 2 * μ y := by
  have p := μ_pos y
  rw [μ,Real.sqrt_le_iff,mul_pow,μ_sq]
  exact ⟨by positivity,by linarith [abs_nonneg y]⟩

theorem compare (h : ℓ≤2) (r : |x| ≤ 2 * |y|) (k : ℕ) (N : ℝ) :
    weight ℓ k N y ≤ 2^(k+2) * weight ℓ k N x := by
  have s := scale_pos N x
  have t := scale_pos N y
  have a := μ_pos x
  have b := μ_pos y
  rw [weight_inv h,weight_inv h,←mul_div_assoc,mul_one,div_le_div_iff₀
    (by positivity) (by positivity),one_mul]
  calc
    _ ≤ (2*μ y)^(2-ℓ) * (2*scale N y)^k := by
      gcongr
      · exact mu_double r
      · exact scale_double r N
    _ = (2:ℝ)^(2-ℓ) * 2^k * (μ y^(2-ℓ) * scale N y^k) := by rw [mul_pow,mul_pow]; ring
    _ ≤ _ := by rw [pow_add,mul_comm ((2:ℝ)^k)]; gcongr <;> norm_num

end

/-! ## A single two-case convolution bound for all nonnegative orders up to two -/

section
open TimeFourier
variable {k j ℓ : ℕ} {N ξ η x y : ℝ}

theorem pair (h : ℓ≤2) (k : ℕ) (N x y : ℝ) :
    envelope k N x * weight ℓ k N y ≤
      2^(k+2) * weight ℓ k N (x+y) * (envelope k N x + envelope k N y) := by
  have C := weight_pos ℓ k N (x+y)
  have a := envelope_pos k N x
  have b := envelope_pos k N y
  by_cases z : |x+y|≤2 * |y|
  · rw [mul_comm (envelope k N x)]
    exact mul_le_mul (compare h z _ _) (le_add_of_nonneg_right b.le) a.le (by positivity)
  have r : |x+y| ≤ 2 * |x| := by linarith [abs_add_le x y]
  have m : μ y ≤ μ (x+y) := Real.sqrt_le_sqrt (by linarith [abs_nonneg y])
  have d : envelope k N x ≤ 2^(k+2) * envelope k N (x+y) := by
    simpa only [weight_zero] using compare (Nat.zero_le 2) r k N
  calc
    _ ≤ (2^(k+2) * envelope k N (x+y)) * (μ (x+y)^ℓ * envelope k N y) := by
      rw [weight]
      exact mul_le_mul d (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (μ_pos _).le m _) b.le) (weight_pos _ _ _ _).le
          ((envelope_pos _ _ _).le.trans d)
    _ = 2^(k+2) * weight ℓ k N (x+y) * envelope k N y := by unfold weight; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left a.le) (by positivity)

def factor (k : ℕ) (N : ℝ) := 2^(k+2) * (16*log N)

theorem factor_pos (k : ℕ) (n : 2≤N) : 0 < factor k N := by
  have := log_pos (by linarith : 1<N)
  unfold factor
  positivity

theorem convolution (n : 2≤N) (l : 1≤k) (h : ℓ≤2) (ξ : ℝ) :
    Integrable (fun η => envelope k N (ξ-η) * weight ℓ k N η) ∧
    (∫ η, envelope k N (ξ-η) * weight ℓ k N η) ≤ factor k N * weight ℓ k N ξ := by
  have i := envelope_integrable n l
  have p := weight_pos ℓ k N ξ
  have c : Continuous (envelope k N) := by
    simpa only [show weight 0 k N = envelope k N from funext (weight_zero k N)]
      using weight_cont 0 k N
  have d : Continuous (fun η => envelope k N (ξ-η) * weight ℓ k N η) :=
    (c.comp (continuous_const (y:=ξ) |>.sub continuous_id)).mul (weight_cont ℓ k N)
  have g (η : ℝ) : envelope k N (ξ-η) * weight ℓ k N η ≤
      2^(k+2) * weight ℓ k N ξ * (envelope k N (ξ-η) + envelope k N η) := by
    simpa only [sub_add_cancel] using pair h k N (ξ-η) η
  have u := ((i.comp_sub_left ξ).add i).const_mul (2^(k+2) * weight ℓ k N ξ)
  have v : Integrable (fun η => envelope k N (ξ-η) * weight ℓ k N η) := by
    apply u.mono' d.aestronglyMeasurable
    refine Eventually.of_forall fun η => ?_
    rw [Real.norm_eq_abs,abs_of_pos (mul_pos (envelope_pos _ _ _) (weight_pos _ _ _ _))]
    exact g η
  refine ⟨v,(integral_mono v u g).trans ?_⟩
  simp only [Pi.add_apply,integral_const_mul,integral_add (i.comp_sub_left ξ) i,
    integral_sub_left_eq_self]
  unfold factor
  rw [mul_right_comm ((2:ℝ)^(k+2)) (16*log N)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [mass n l]

end

end TimeAlgebra

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.TimeAlgebra.integral_one
#print axioms MigrationGeometry.Carrier.TimeAlgebra.mass
#print axioms MigrationGeometry.Carrier.TimeAlgebra.weight_inv
#print axioms MigrationGeometry.Carrier.TimeAlgebra.weight_le_one
#print axioms MigrationGeometry.Carrier.TimeAlgebra.weight_integrable
#print axioms MigrationGeometry.Carrier.TimeAlgebra.compare
#print axioms MigrationGeometry.Carrier.TimeAlgebra.pair
#print axioms MigrationGeometry.Carrier.TimeAlgebra.convolution
