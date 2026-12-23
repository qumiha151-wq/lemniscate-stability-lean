import Migration.Carrier.TimeFourier.PastExtension

/-! # Fourier identity and scale estimates for the exponentially weighted physical fields -/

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

def tail (N t : ℝ) : ℝ := Real.exp (-(N^2/4)*|t|)

theorem tail_mass (n : 0<N) :
    Integrable (tail N) ∧ (∫ t, tail N t) = 8/N^2 := by
  have a : 0 < N^2/4 := by positivity
  have l : EqOn (fun t => exp (N^2/4*t)) (tail N) (Iic 0) := by
    intro t h
    simp [tail,abs_of_nonpos (show t≤0 from h)]
  have r : EqOn (fun t => exp (-(N^2/4)*t)) (tail N) (Ioi 0) := by
    intro t h
    simp [tail,abs_of_pos (show 0<t from h)]
  have b := neg_lt_zero.mpr a
  have u : Integrable (tail N) := by
    rw [←integrableOn_univ,←Iic_union_Ioi (a:=(0:ℝ)),integrableOn_union]
    exact ⟨(integrableOn_exp_mul_Iic a 0).congr_fun l measurableSet_Iic,
      (integrableOn_exp_mul_Ioi b 0).congr_fun r measurableSet_Ioi⟩
  refine ⟨u,?_⟩
  rw [←integral_add_compl (measurableSet_Iic (a:=(0:ℝ))) u,compl_Iic,
    ←setIntegral_congr_fun measurableSet_Iic l,←setIntegral_congr_fun measurableSet_Ioi r,
    integral_exp_mul_Iic a,integral_exp_mul_Ioi b,mul_zero,mul_zero,exp_zero]
  ring

def damp (α t : ℝ) := exp (-α*t)

theorem damp_bound (a : α∈Icc 0 (1/2)) (n : 2≤N) (t : ℝ) :
    damp α t * exp (-|N^2*t|/2) ≤ tail N t := by
  rw [damp,tail,←exp_add,exp_le_exp,abs_mul,abs_of_nonneg (sq_nonneg N)]
  have i : -α*t ≤ α*|t| := by rw [neg_mul,←mul_neg]; gcongr; exacts [a.1,neg_le_abs _]
  linarith only [i,mul_le_mul_of_nonneg_right
    (show α≤N^2/4 by nlinarith [a.2]) (abs_nonneg t)]

end

/-! ## Physical time derivatives as a shifted sequence of rescaled fields -/

section
variable {m j : ℕ} {f g : ℝ → ℝ} {x y A : ℝ}
variable {α N ξ : ℝ}
open scoped FourierTransform

/-- Normalized bounds in the fast variable. The constants are common to a family,
while the amplitude may depend on its parameters. -/
structure Bounds (C : ℕ → ℝ) (A : ℝ) (f : ℝ → ℝ) : Prop where
  pos : ∀ j, 0 < C j
  nonneg : 0 ≤ A
  smooth : ContDiffOn ℝ ∞ f (Iic 0)
  estimate : ∀ j x, x≤0 → |iteratedDerivWithin j f (Iic 0) x| ≤ C j * A * exp (x/2)

def wave (m j : ℕ) (α N : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℂ :=
  ↑(damp α t * jet m j f (N^2*t))

theorem wave_past (m : ℕ) (α N : ℝ) (f : ℝ → ℝ) {t : ℝ} (h : t≤0) :
    wave m 0 α N f t = ↑(damp α t * f (N^2*t)) := by
  rw [wave,jet_zero _ (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg N) h)]

theorem wave_deriv (e : j<m) (s : ContDiffOn ℝ ∞ f (Iic 0)) (t : ℝ) :
    HasDerivAt (wave m j α N f)
      ((N:ℂ)^2 * wave m (j+1) α N f t - (α:ℂ) * wave m j α N f t) t := by
  have u := ((hasDerivAt_id' t).const_mul (-α)).exp
  have v := (jet_derivative e s (N^2*t)).comp t ((hasDerivAt_id' t).const_mul (N^2))
  apply (u.mul v).ofReal_comp.congr_deriv
  simp only [wave,damp,Function.comp_apply,Complex.ofReal_add,Complex.ofReal_mul,
    Complex.ofReal_one,Complex.ofReal_neg,Complex.ofReal_pow]
  ring

variable {C : ℕ → ℝ}

theorem Bounds.wave_bound (b : Bounds C A f) (a : α∈Icc 0 (1/2)) (n : 2≤N)
    (m j : ℕ) (t : ℝ) :
    ‖wave m j α N f t‖ ≤ cost m j * (C j*A) * tail N t := by
  have k : 0 ≤ cost m j * (C j*A) :=
    mul_nonneg (zero_le_one.trans (cost_ge m j)) (mul_nonneg (b.pos _).le b.nonneg)
  have i := decay (mul_nonneg (b.pos j).le b.nonneg) (b.estimate j) m j (N^2*t)
  rw [wave,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (show 0<damp α t from exp_pos _)]
  apply (mul_le_mul_of_nonneg_left i (exp_pos _).le).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (damp_bound a n t) k

theorem Bounds.integrable (b : Bounds C A f) (a : α∈Icc 0 (1/2)) (n : 2≤N) (e : j<m) :
    Integrable (wave m j α N f) := by
  have d : Continuous (wave m j α N f) :=
    continuous_iff_continuousAt.mpr fun t => (wave_deriv e b.smooth t).continuousAt
  exact ((tail_mass (by linarith : 0<N)).1.const_mul (cost m j * (C j*A))).mono'
    d.aestronglyMeasurable (Eventually.of_forall (b.wave_bound a n m j))

end

/-! ## The exact frequency shift for a real exponential weight -/

section
variable {m j : ℕ} {f g : ℝ → ℝ} {x y A : ℝ}
variable {α N ξ : ℝ}
open scoped FourierTransform
variable {u v : ℝ → ℂ}

/-- We use angular frequencies. -/
def kernel (ξ t : ℝ) := Complex.exp (↑(-t*ξ)*Complex.I)
def transform (u : ℝ → ℂ) (ξ : ℝ) := 𝓕 u (ξ/(2*π))

theorem kernel_norm (ξ t : ℝ) : ‖kernel ξ t‖ = 1 := by
  simp [kernel,Complex.norm_exp]

theorem formula (u : ℝ → ℂ) (ξ : ℝ) : transform u ξ = ∫ t, kernel ξ t * u t := by
  rw [transform,Real.fourier_real_eq_integral_exp_smul]
  congr 1
  funext t
  rw [smul_eq_mul,kernel,show -2 * π * t * (ξ/(2*π)) = -t*ξ by
    have := Real.pi_pos
    field_simp]

theorem kernel_integrable (i : Integrable u) (ξ : ℝ) :
    Integrable (fun t => kernel ξ t * u t) :=
  i.bdd_mul (show Continuous (kernel ξ) from by unfold kernel; fun_prop).aestronglyMeasurable
    (Eventually.of_forall fun t => (kernel_norm ξ t).le)

theorem norm_transform (u : ℝ → ℂ) (ξ : ℝ) :
    ‖transform u ξ‖ ≤ ∫ t, ‖u t‖ := by
  rw [formula]
  apply (norm_integral_le_integral_norm _).trans
  simp only [norm_mul,kernel_norm,one_mul,le_refl]

theorem transform_sub (i : Integrable u) (k : Integrable v) (a b : ℂ) (ξ : ℝ) :
    transform (fun t => a*u t - b*v t) ξ = a * transform u ξ - b * transform v ξ := by
  rw [formula,formula,formula,←integral_const_mul,←integral_const_mul,
    ←integral_sub ((kernel_integrable i ξ).const_mul a) ((kernel_integrable k ξ).const_mul b)]
  congr 1
  funext t
  ring

theorem shifted (i : Integrable u) (k : Integrable v)
    (d : ∀ t, HasDerivAt u ((N:ℂ)^2*v t - (α:ℂ)*u t) t) (ξ : ℝ) :
    (ξ*Complex.I + α) * transform u ξ = (N:ℂ)^2 * transform v ξ := by
  have w : deriv u = fun t => (N:ℂ)^2*v t - (α:ℂ)*u t := funext fun t => (d t).deriv
  have p : Integrable (deriv u) := by rw [w]; exact (k.const_mul _).sub (i.const_mul _)
  have a : transform (deriv u) ξ = (ξ*Complex.I) * transform u ξ := by
    rw [transform,Real.fourier_deriv i (fun t => (d t).differentiableAt) p,
      transform]
    simp only [smul_eq_mul,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat]
    have h : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
  rw [w,transform_sub k i] at a
  linear_combination -a

end

/-! ## Direct size estimate and one integration by parts for the fast profiles -/

section
variable {m j : ℕ} {f g : ℝ → ℝ} {x y A : ℝ}
variable {α N ξ : ℝ}
open scoped FourierTransform
variable {C : ℕ → ℝ}

theorem shift_modulus (ξ α : ℝ) : |ξ| ≤ ‖(ξ:ℂ) * Complex.I + α‖ := by
  simpa using Complex.abs_im_le_norm ((ξ:ℂ) * Complex.I + α)

theorem Bounds.step (b : Bounds C A f) (a : α∈Icc 0 (1/2)) (n : 2≤N)
    (e : j+1<m) (ξ : ℝ) :
    |ξ| * ‖transform (wave m j α N f) ξ‖ ≤
      N^2 * ‖transform (wave m (j+1) α N f) ξ‖ := by
  have h := Nat.lt_of_succ_lt e
  have p : 0<N := by linarith
  apply (mul_le_mul_of_nonneg_right (shift_modulus ξ α) (norm_nonneg _)).trans
  rw [←norm_mul,shifted (b.integrable a n h) (b.integrable a n e)
    (wave_deriv h b.smooth),norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p]

theorem Bounds.size (b : Bounds C A f) (a : α∈Icc 0 (1/2)) (n : 2≤N)
    (e : j<m) (ξ : ℝ) :
    ‖transform (wave m j α N f) ξ‖ ≤ (8*cost m j*C j) * A / N^2 := by
  have p : 0<N := by linarith
  obtain ⟨v,r⟩ := tail_mass p
  apply (norm_transform _ _).trans
  apply (integral_mono (b.integrable a n e).norm (v.const_mul _) (b.wave_bound a n m j)).trans
  rw [integral_const_mul,r]
  exact le_of_eq (by ring)

end

end TimeFourier

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.TimeFourier.tail_mass
#print axioms MigrationGeometry.Carrier.TimeFourier.damp_bound
#print axioms MigrationGeometry.Carrier.TimeFourier.wave_deriv
#print axioms MigrationGeometry.Carrier.TimeFourier.Bounds.integrable
#print axioms MigrationGeometry.Carrier.TimeFourier.shifted
#print axioms MigrationGeometry.Carrier.TimeFourier.norm_transform
#print axioms MigrationGeometry.Carrier.TimeFourier.Bounds.step
#print axioms MigrationGeometry.Carrier.TimeFourier.Bounds.size
