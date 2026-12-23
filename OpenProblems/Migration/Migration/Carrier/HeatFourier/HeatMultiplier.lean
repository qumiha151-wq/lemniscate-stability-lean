import Migration.Carrier.SlowHeat.ThinWindow

/-! # Exact rational Fourier multipliers and the derivative shift for the weighted heat modes -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace HeatFourier

section
open TimeFourier SlowHeat Finset
variable {J k j i : ℕ} {α N r s ξ t : ℝ}

def advance (α ξ : ℝ) := (ξ:ℂ)*Complex.I + α
def pole (s r α ξ : ℝ) := (s:ℂ)*r - advance α ξ
def modeSignal (J j : ℕ) (α r t : ℝ) : ℂ := ↑(damp α t * Reflection.jet J j r t)
def multiplier (J j : ℕ) (α r : ℝ) := transform (modeSignal J j α r)

theorem pole_re (s r α ξ : ℝ) : (pole s r α ξ).re = s*r-α := by
  simp [pole,advance]

theorem pole_im (s r α ξ : ℝ) : (pole s r α ξ).im = -ξ := by
  simp [pole,advance]

theorem left_pos (a : α∈Set.Icc (0:ℝ) (1/2)) (b : 1≤r) (ξ : ℝ) :
    0 < (pole 1 r α ξ).re := by
  rw [pole_re]; linarith [a.2]

theorem right_neg (a : α∈Set.Icc (0:ℝ) (1/2)) (b : 1≤r) (ξ : ℝ) (i : ℕ) :
    (pole (node i) r α ξ).re < 0 := by
  rw [pole_re]
  linarith [a.1,mul_le_mul_of_nonneg_right (node_le i) (zero_le_one.trans b)]

theorem exp_atom (s r α ξ t : ℝ) :
    kernel ξ t * ↑(damp α t) * ↑(exp (r*(s*t))) =
      Complex.exp (pole s r α ξ * t) := by
  rw [kernel,damp,Complex.ofReal_exp,Complex.ofReal_exp,←Complex.exp_add,←Complex.exp_add,
    pole,advance]
  push_cast
  ring_nf

def integrand (J j : ℕ) (α r ξ t : ℝ) := kernel ξ t * modeSignal J j α r t

theorem integrand_past (J j : ℕ) (α r ξ : ℝ) :
    EqOn (integrand J j α r ξ)
      (fun t => (r:ℂ)^j * Complex.exp (pole 1 r α ξ*t)) (Iic 0) := by
  intro t h
  simp only [integrand,modeSignal,Reflection.past_jet J j r (show t≤0 from h),
    ←exp_atom,one_mul,Complex.ofReal_mul,Complex.ofReal_pow]
  ring

theorem integrand_future (J j : ℕ) (α r ξ : ℝ) :
    EqOn (integrand J j α r ξ)
      (fun t => ∑ i ∈ range (J+1),
        (↑(coeff J i) * (node i:ℂ)^j * (r:ℂ)^j) *
        Complex.exp (pole (node i) r α ξ*t)) (Ioi 0) := by
  intro t h
  simp only [integrand,modeSignal,Reflection.jet,TimeFourier.extend,
    if_neg (not_le.mpr (show 0<t from h)),reflected,Complex.ofReal_mul,Complex.ofReal_sum,
    Complex.ofReal_pow,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [←exp_atom]
  ring

end

/-! ## An exact rational Fourier multiplier for the matched time extension -/

section
open TimeFourier SlowHeat Finset
variable {J k j i : ℕ} {α N r s ξ t : ℝ}

def fraction (j : ℕ) (s r α ξ : ℝ) : ℂ := ((s:ℂ)*r)^j / pole s r α ξ

theorem past_integral (a : α∈Set.Icc (0:ℝ) (1/2)) (b : 1≤r) (J j : ℕ) (ξ : ℝ) :
    IntegrableOn (integrand J j α r ξ) (Iic 0) ∧
    (∫ t in Iic 0, integrand J j α r ξ t) = fraction j 1 r α ξ := by
  have p := left_pos a b ξ
  rw [integrableOn_congr_fun (integrand_past J j α r ξ) measurableSet_Iic,
    setIntegral_congr_fun measurableSet_Iic (integrand_past J j α r ξ),
    integral_const_mul,integral_exp_mul_complex_Iic p]
  exact ⟨(integrableOn_exp_mul_complex_Iic p 0).const_mul _,by simp [fraction,div_eq_mul_inv]⟩

theorem future_integral (a : α∈Set.Icc (0:ℝ) (1/2)) (b : 1≤r) (J j : ℕ) (ξ : ℝ) :
    IntegrableOn (integrand J j α r ξ) (Ioi 0) ∧
    (∫ t in Ioi 0, integrand J j α r ξ t) =
      -(∑ i ∈ range (J+1), (coeff J i:ℂ) * fraction j (node i) r α ξ) := by
  have p := right_neg a b ξ
  have v (i : ℕ) (_ : i ∈ range (J+1)) : IntegrableOn (fun t : ℝ =>
      (↑(coeff J i) * (node i:ℂ)^j * (r:ℂ)^j) *
        Complex.exp (pole (node i) r α ξ*t)) (Ioi (0:ℝ)) :=
    (integrableOn_exp_mul_complex_Ioi (p i) 0).const_mul _
  rw [integrableOn_congr_fun (integrand_future J j α r ξ) measurableSet_Ioi,
    setIntegral_congr_fun measurableSet_Ioi (integrand_future J j α r ξ)]
  refine ⟨integrable_finsetSum _ v,?_⟩
  rw [integral_finsetSum _ v,←sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  rw [integral_const_mul,integral_exp_mul_complex_Ioi (p i),Complex.ofReal_zero,mul_zero,
    Complex.exp_zero,fraction,mul_pow]
  ring

theorem explicit (a : α∈Set.Icc (0:ℝ) (1/2)) (b : 1≤r) (J j : ℕ) (ξ : ℝ) :
    Integrable (integrand J j α r ξ) ∧
    multiplier J j α r ξ = fraction j 1 r α ξ -
      ∑ i ∈ range (J+1), (coeff J i:ℂ) * fraction j (node i) r α ξ := by
  obtain ⟨l,h⟩ := past_integral a b J j ξ
  obtain ⟨v,w⟩ := future_integral a b J j ξ
  have u : Integrable (integrand J j α r ξ) := by
    rw [←integrableOn_univ,←Iic_union_Ioi (a:=(0:ℝ)),integrableOn_union]
    exact ⟨l,v⟩
  refine ⟨u,?_⟩
  rw [multiplier,formula]
  change (∫ t, integrand J j α r ξ t) = _
  rw [←integral_add_compl (measurableSet_Iic (a:=(0:ℝ))) u,compl_Iic,h,w,sub_eq_add_neg]

theorem mode_integrable (a : α∈Set.Icc (0:ℝ) (1/2)) (b : 1≤r) (J j : ℕ) :
    Integrable (modeSignal J j α r) := by
  have h : integrand J j α r 0 = modeSignal J j α r := by
    ext t
    simp [integrand,kernel]
  rw [←h]
  exact (explicit a b J j _).1

end

/-! ## Match the exact derivative shift across all frequencies -/

section
open TimeFourier SlowHeat Finset
variable {J k j i : ℕ} {α N r s ξ t : ℝ}

theorem mode_continuous (w : j≤J) (α r : ℝ) :
    Continuous (modeSignal J j α r) :=
  Complex.continuous_ofReal.comp ((show Continuous (damp α) from by unfold damp; fun_prop).mul
    (Reflection.continuous w r))

theorem mode_derivative (w : j<J) (r α t : ℝ) :
    HasDerivAt (modeSignal J j α r)
      ((↑(1:ℝ):ℂ)^2*modeSignal J (j+1) α r t - (α:ℂ)*modeSignal J j α r t) t := by
  have u := ((hasDerivAt_id' t).const_mul (-α)).exp
  apply (u.mul (Reflection.derivative w r t)).ofReal_comp.congr_deriv
  simp only [modeSignal,damp,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_one,
    Complex.ofReal_neg]
  ring

theorem step (a : α∈Set.Icc (0:ℝ) (1/2)) (b : 1≤r) (w : j<J) (ξ : ℝ) :
    advance α ξ * multiplier J j α r ξ = multiplier J (j+1) α r ξ := by
  simpa only [Complex.ofReal_one,one_pow,one_mul,advance,multiplier] using
    shifted (N:=1) (α:=α) (mode_integrable a b J j) (mode_integrable a b J (j+1))
      (mode_derivative w r α) ξ

theorem advance_power (a : α∈Set.Icc (0:ℝ) (1/2)) (b : 1≤r) (w : j+k≤J) (ξ : ℝ) :
    advance α ξ ^ k * multiplier J j α r ξ = multiplier J (j+k) α r ξ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_assoc,ih (by omega),step a b (by omega),Nat.add_assoc]

end

end HeatFourier

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.HeatFourier.integrand_past
#print axioms MigrationGeometry.Carrier.HeatFourier.integrand_future
#print axioms MigrationGeometry.Carrier.HeatFourier.explicit
#print axioms MigrationGeometry.Carrier.HeatFourier.mode_integrable
#print axioms MigrationGeometry.Carrier.HeatFourier.mode_derivative
#print axioms MigrationGeometry.Carrier.HeatFourier.advance_power
