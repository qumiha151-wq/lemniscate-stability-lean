import Migration.Carrier.TimeFourier.WeightedTransform

/-! # Simultaneous Fourier estimates, absolute integrability and exact recovery of past signals -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace TimeFourier

section
variable {m j : ℕ} {f g : ℝ → ℝ} {x y A : ℝ}
variable {α N ξ : ℝ}
open scoped FourierTransform
variable {C : ℕ → ℝ} {k : ℕ}

def scale (N ξ : ℝ) := 1 + |ξ| / N^2

theorem scale_ge (N ξ : ℝ) : 1 ≤ scale N ξ := le_add_of_nonneg_right (by positivity)

theorem scale_pos (N ξ : ℝ) : 0 < scale N ξ := zero_lt_one.trans_le (scale_ge _ _)

def price (C : ℕ → ℝ) (m : ℕ) : ℕ → ℕ → ℝ
  | 0,j => 8 * cost m j * C j
  | k+1,j => price C m k j + price C m k (j+1)

theorem price_pos (c : ∀ i, 0<C i) (m k j : ℕ) : 0<price C m k j := by
  induction k generalizing j with
  | zero =>
    rw [price]
    exact mul_pos (mul_pos (by norm_num) (zero_lt_one.trans_le (cost_ge _ _))) (c _)
  | succ k ih => rw [price]; exact add_pos (ih _) (ih _)

theorem Bounds.decay (b : Bounds C A f) (a : α∈Icc 0 (1/2)) (n : 2≤N)
    (e : j+k<m) (ξ : ℝ) :
    scale N ξ ^ k * ‖transform (wave m j α N f) ξ‖ ≤ price C m k j * A / N^2 := by
  induction k generalizing j with
  | zero =>
    rw [pow_zero,one_mul,price]
    exact b.size a n e ξ
  | succ k ih =>
    have p : 0<N := by linarith
    have w : |ξ| / N^2 * ‖transform (wave m j α N f) ξ‖ ≤
        ‖transform (wave m (j+1) α N f) ξ‖ := by
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm _ (N^2)]
      exact b.step a n (by omega) ξ
    rw [pow_succ,mul_assoc,price,add_mul,add_div]
    have u := add_le_add (ih (j:=j) (by omega)) (ih (j:=j+1) (by omega))
    rw [←mul_add] at u
    apply le_trans _ u
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (scale_pos _ _).le _)
    rw [scale,add_mul,one_mul]
    exact add_le_add le_rfl w

end

/-! ## The type-one time weight gains one inverse power of the spatial frequency -/

section
variable {m j : ℕ} {f g : ℝ → ℝ} {x y A : ℝ}
variable {α N ξ : ℝ}
open scoped FourierTransform
variable {k : ℕ} {R : ℝ}

def μ (ξ : ℝ) := Real.sqrt (1+|ξ|)
def envelope (k : ℕ) (N ξ : ℝ) := 1 / ((1+|ξ|) * scale N ξ ^ k)

theorem μ_pos (ξ : ℝ) : 0<μ ξ := by unfold μ; positivity
theorem μ_sq (ξ : ℝ) : μ ξ ^ 2 = 1+|ξ| := Real.sq_sqrt (by positivity)

theorem envelope_pos (k : ℕ) (N ξ : ℝ) : 0 < envelope k N ξ := by
  have := scale_pos N ξ
  unfold envelope
  positivity

theorem scale_sq (n : 2≤N) (ξ : ℝ) : 1+|ξ| ≤ N^2 * scale N ξ := by
  have p : 0<N := by linarith
  rw [scale,mul_add,mul_div_cancel₀ _ (by positivity)]
  nlinarith

theorem scale_root (n : 2≤N) (ξ : ℝ) : μ ξ ≤ N * scale N ξ := by
  have p : 0<N := by linarith
  have w := scale_pos N ξ
  refine Real.sqrt_le_iff.mpr ⟨by positivity,(scale_sq n ξ).trans ?_⟩
  rw [mul_pow,pow_two (scale _ _)]
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right w.le (scale_ge N ξ)) (sq_nonneg _)

theorem weights (n : 2≤N) (r : 0≤R)
    (e : scale N ξ ^ (k+1) * R ≤ A / N^2) :
    R ≤ A * envelope k N ξ ∧ R ≤ A/N * (μ ξ * envelope k N ξ) := by
  have p : 0<N := by linarith
  have i := μ_pos ξ
  have w := scale_pos N ξ
  rw [le_div_iff₀ (by positivity),pow_succ] at e
  constructor
  · rw [envelope,←mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
    calc
      _ ≤ R * (N^2 * scale N ξ * scale N ξ^k) := by gcongr; exact scale_sq n ξ
      _ = _ := by ring
      _ ≤ _ := e
  · rw [envelope,←μ_sq,←mul_div_assoc,mul_one,←mul_div_assoc,
      le_div_iff₀ (by positivity),div_mul_eq_mul_div,le_div_iff₀ p]
    rw [show R*(μ ξ^2 * scale N ξ^k)*N = R*(μ ξ * scale N ξ^k)*N*μ ξ by ring]
    apply mul_le_mul_of_nonneg_right _ i.le
    calc
      _ ≤ R * (N * scale N ξ * scale N ξ^k) * N := by gcongr; exact scale_root n ξ
      _ = _ := by ring
      _ ≤ _ := e

end

/-! ## Absolute integrability and exact inversion with the angular-frequency normalization -/

section
variable {m j : ℕ} {f g : ℝ → ℝ} {x y A : ℝ}
variable {α N ξ : ℝ}
open scoped FourierTransform
variable {u : ℝ → ℂ} {k : ℕ}

theorem transform_continuous (i : Integrable u) : Continuous (transform u) := by
  have e : Continuous (𝓕 u) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ i
  exact e.comp (continuous_id.div_const _)

theorem envelope_integrable (n : 2≤N) (h : 1≤k) : Integrable (envelope k N) := by
  have s : Continuous (scale N) := by unfold scale; fun_prop
  have d : Continuous (envelope k N) := by
    unfold envelope
    exact continuous_const.div ((continuous_const.add continuous_id.abs).mul (s.pow _))
      (fun x => mul_ne_zero (by positivity) (pow_ne_zero _ (scale_pos _ _).ne'))
  refine (integrable_inv_one_add_sq.const_mul (N^2)).mono' d.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  have v := scale_pos N x
  have w : 1+|x| ≤ N^2 * scale N x ^ k :=
    (scale_sq n x).trans (mul_le_mul_of_nonneg_left
      (by simpa using pow_le_pow_right₀ (scale_ge N x) h) (sq_nonneg _))
  rw [Real.norm_eq_abs,abs_of_pos (envelope_pos _ _ _),envelope,←div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  calc
    _ ≤ (1+|x|)*(1+|x|) := by nlinarith [sq_abs x,abs_nonneg x]
    _ ≤ (1+|x|)*(N^2*scale N x^k) := by gcongr
    _ = _ := by ring

def inverse (U : ℝ → ℂ) (t : ℝ) :=
  ((2*π:ℝ):ℂ)⁻¹ * ∫ ξ, kernel (-t) ξ * U ξ

theorem inverse_transform (i : Integrable u) (k : Integrable (transform u))
    (d : Continuous u) : inverse (transform u) = u := by
  have p : 0 < 2*π := by positivity
  have v : Integrable (𝓕 u) := (integrable_comp_div_iff _ p.ne').mp k
  funext t
  have h : (fun ξ => kernel (-t) ξ * transform u ξ) =
      (fun ξ => Complex.exp (↑(-2*π*(ξ/(2*π))*(-t))*Complex.I) • 𝓕 u (ξ/(2*π))) := by
    funext x
    rw [kernel,transform,smul_eq_mul,show -2*π*(x/(2*π))*(-t) = -x*(-t) by
      have := Real.pi_pos
      field_simp]
  rw [inverse,h,Measure.integral_comp_div
    (fun x => Complex.exp (↑(-2*π*x*(-t))*Complex.I) • 𝓕 u x),
    ←Real.fourier_real_eq_integral_exp_smul,←Real.fourierInv_eq_fourier_neg,
    d.fourierInv_fourier_eq i v,abs_of_pos p,Complex.real_smul,inv_mul_cancel_left₀]
  exact_mod_cast p.ne'

end

/-! ## A genuine Fourier density attaining the two simultaneous bounds -/

section
variable {m j : ℕ} {f g : ℝ → ℝ} {x y A : ℝ}
variable {α N ξ : ℝ}
open scoped FourierTransform
variable {C : ℕ → ℝ} {k : ℕ}

/-- Two extra orders suffice for the type-zero and type-one estimates. -/
def signal (k : ℕ) (α N : ℝ) (f : ℝ → ℝ) := wave (k+2) 0 α N f
def spectrum (k : ℕ) (α N : ℝ) (f : ℝ → ℝ) := transform (signal k α N f)
def constant (C : ℕ → ℝ) (k : ℕ) := price C (k+2) (k+1) 0

theorem constant_pos (c : ∀ j, 0<C j) (k : ℕ) : 0<constant C k := price_pos c _ _ _

theorem Bounds.spectral (b : Bounds C A f) (a : α∈Icc 0 (1/2)) (n : 2≤N)
    (k : ℕ) (ξ : ℝ) :
    ‖spectrum k α N f ξ‖ ≤ constant C k * A * envelope k N ξ ∧
    ‖spectrum k α N f ξ‖ ≤ constant C k * A / N * (μ ξ * envelope k N ξ) :=
  weights n (norm_nonneg _) (b.decay (j:=0) (m:=k+2) (k:=k+1) a n (by omega) ξ)

theorem Bounds.representation (b : Bounds C A f) (a : α∈Icc 0 (1/2)) (n : 2≤N)
    (h : 1≤k) :
    Continuous (spectrum k α N f) ∧ Integrable (spectrum k α N f) ∧
    ∀ t : ℝ, t≤0 → inverse (spectrum k α N f) t = ↑(damp α t * f (N^2*t)) := by
  have i : Integrable (signal k α N f) := b.integrable a n (by omega)
  have d : Continuous (signal k α N f) :=
    continuous_iff_continuousAt.mpr fun t => (wave_deriv (by omega) b.smooth t).continuousAt
  have v := transform_continuous i
  have w : Integrable (spectrum k α N f) :=
    ((envelope_integrable n h).const_mul (constant C k*A)).mono' v.aestronglyMeasurable
      (Eventually.of_forall fun ξ => (b.spectral a n k ξ).1)
  refine ⟨v,w,fun t ht => ?_⟩
  rw [spectrum,inverse_transform i w d,signal,wave_past _ _ _ _ ht]

end

end TimeFourier

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.TimeFourier.Bounds.decay
#print axioms MigrationGeometry.Carrier.TimeFourier.weights
#print axioms MigrationGeometry.Carrier.TimeFourier.envelope_integrable
#print axioms MigrationGeometry.Carrier.TimeFourier.inverse_transform
#print axioms MigrationGeometry.Carrier.TimeFourier.Bounds.spectral
#print axioms MigrationGeometry.Carrier.TimeFourier.Bounds.representation
