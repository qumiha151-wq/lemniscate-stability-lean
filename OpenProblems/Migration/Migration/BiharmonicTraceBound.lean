import Migration.BiharmonicTraceProfile
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

noncomputable section
open Set MeasureTheory AddCircle
namespace MigrationGeometry.BiharmonicCircle

def integralFactor (d : ℕ) := (2:ℝ)^(-traceExponent d)*Real.Gamma (traceExponent d)/4
def heatConstant (m : ℕ) := Real.sqrt (2*(integralFactor (2*m)+peakFactor (2*m)))

theorem profile_integral (d : ℕ) {t : ℝ} (ht : 0<t) :
    (∫ x in Ioi (0:ℝ),traceProfile d t x)=integralFactor d*t^(-traceExponent d) := by
  have h:=integral_rpow_mul_exp_neg_mul_rpow (p:=4) (q:=(d:ℝ)) (b:=2*t)
    (by norm_num) (by linarith only [Nat.cast_nonneg (α:=ℝ) d]) (by positivity)
  simp only [Real.rpow_natCast,Real.rpow_ofNat] at h
  unfold traceProfile integralFactor traceExponent
  rw [h,Real.mul_rpow (by norm_num) ht.le,neg_div]
  ring

private theorem norm_symbol_eq (m : ℕ) (t : ℝ) (n : ℤ) :
    ‖derivSymbol m t n‖^2=traceProfile (2*m) t |(n:ℝ)| := by
  change ‖(Complex.I*((n:ℝ):ℂ))^m*((Real.exp (-t*(n:ℝ)^4):ℝ):ℂ)‖^2=_
  simp only [norm_mul,norm_pow,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _),mul_pow,←pow_mul]
  rw [show m*2=2*m by omega,show Real.exp (-t*(n:ℝ)^4)^2=Real.exp (-(2*t)*(n:ℝ)^4) by
    rw [sq,←Real.exp_add]; congr 1; ring]
  simp [traceProfile,Even.pow_abs (show Even 4 by decide)]

theorem trace_nonnegative_modes (m : ℕ) {t : ℝ} (ht : 0<t) (hsmall : t≤1) :
    ∑' k:ℕ,traceProfile (2*m) t k ≤
    (integralFactor (2*m)+peakFactor (2*m))*t^(-traceExponent (2*m)) := by
  let d:=2*m
  have sumZ := (summable_int_iff_summable_nat_and_neg.mp (trace_summable m ht)).1
  have summ : Summable (fun k:ℕ=>traceProfile d t k) := by simpa [norm_symbol_eq,d] using sumZ
  have integr := integrableOn_rpow_mul_exp_neg_mul_rpow (p:=4) (s:=(d:ℝ)) (b:=2*t)
    (by linarith only [Nat.cast_nonneg (α:=ℝ) d]) (by norm_num) (by positivity)
  have integr' : IntegrableOn (traceProfile d t) (Ioi 0) := by
    change IntegrableOn (fun x:ℝ=>x^d*Real.exp (-(2*t)*x^4)) (Ioi 0)
    simpa only [Real.rpow_natCast,Real.rpow_ofNat] using integr
  have un := profile_unimodal d ht
  have endpt := unimodal_tsum (peakAt_nonneg d ht) (f:=traceProfile d t) (by unfold traceProfile; fun_prop) un.1 un.2
    (fun x hx=> by have hx':0≤x:=hx; unfold traceProfile; positivity) integr' summ
  rw [profile_integral d ht,profile_peak d ht] at endpt
  have hscale : t^(-(d:ℝ)/4) ≤ t^(-traceExponent d) :=
    Real.rpow_le_rpow_of_exponent_ge ht hsmall (by unfold traceExponent; linarith)
  have pos : 0≤peakFactor d := by unfold peakFactor; positivity
  linarith only [endpt,mul_le_mul_of_nonneg_left hscale pos]

theorem heat_multiplier_norm (m : ℕ) {t : ℝ} (ht : 0<t) (hsmall : t≤1) :
    ‖multiplierVector m ht‖ ≤ heatConstant m*t^(-traceExponent (2*m)/2) := by
  let d:=2*m
  let a:ℕ→ℝ := fun k=>traceProfile d t k
  let b:ℤ→ℝ := fun k=>‖derivSymbol m t k‖^2
  have natval (k:ℕ) : b k=a k := by simp [b,a,d,norm_symbol_eq]
  have negval (k:ℕ) : b (-(k+1:ℤ))=a (k+1) := by
    change ‖derivSymbol m t (-(k+1:ℤ))‖^2=traceProfile (2*m) t (k+1:ℕ)
    rw [norm_symbol_eq,Int.cast_neg,abs_neg,abs_of_nonneg (by positivity)]
    norm_cast
  have sa : Summable a := by
    have hh : Summable (fun k:ℕ=>b k) := (summable_int_iff_summable_nat_and_neg.mp (trace_summable m ht)).1
    simpa only [natval] using hh
  have sb := (summable_nat_add_iff 1).mpr sa
  have pair := tsum_of_nat_of_neg_add_one (f:=b)
    (by simpa only [natval] using sa) (by simpa only [negval] using sb)
  simp only [natval,negval] at pair
  have split:=sa.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one] at split
  have nonneg : 0≤a 0 := by dsimp [a,traceProfile]; positivity
  have bound := trace_nonnegative_modes m ht hsmall
  have tr : ‖multiplierVector m ht‖^2=∑' k:ℤ,b k := by
    simpa [b,multiplierVector] using (lp.norm_rpow_eq_tsum (p:=2) (by norm_num) (multiplierVector m ht))
  have integ : 0 ≤ integralFactor d := by
    unfold integralFactor
    have hE : 0<traceExponent d := by unfold traceExponent; positivity
    exact div_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.Gamma_pos_of_pos hE).le) (by norm_num)
  have peak : 0≤peakFactor d := by unfold peakFactor; positivity
  have hs : 0≤2*(integralFactor d+peakFactor d) := by positivity
  have scale : (heatConstant m*t^(-traceExponent d/2))^2 =
      2*(integralFactor d+peakFactor d)*t^(-traceExponent d) := by
    rw [mul_pow,heatConstant,Real.sq_sqrt hs,←Real.rpow_natCast,←Real.rpow_mul ht.le]
    norm_num
  have st : ‖multiplierVector m ht‖^2 ≤ (heatConstant m*t^(-traceExponent d/2))^2 := by
    rw [tr,pair,scale]
    change ∑' k:ℕ,a k ≤ (integralFactor d+peakFactor d)*t^(-traceExponent d) at bound
    linarith only [split,nonneg,bound]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg ht.le _))).mp st

/-- The normalized circle has period 2π. The exponent is (2m+1)/8. -/
theorem angular_heat_power_bound (m : ℕ) {t : ℝ} (ht : 0<t) (hsmall : t≤1)
    [Fact (0<2*Real.pi)] (f : CircleL2 (2*Real.pi)) :
    ∃g : C(AddCircle (2*Real.pi),ℂ),
      HasSum (fun n : ℤ=>(derivSymbol m t n*fourierCoeff f n) • fourier n) g ∧
      ‖g‖ ≤ heatConstant m*t^(-((2*(m:ℝ)+1)/8))*‖f‖ := by
  obtain ⟨g,series,b⟩:=angular_heat_derivatives m ht f
  refine ⟨g,series,b.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg f))⟩
  simpa [traceExponent,show ∀x:ℝ, -(x/4)/2= -(x/8) by intro x; ring] using heat_multiplier_norm m ht hsmall

end MigrationGeometry.BiharmonicCircle
#print axioms MigrationGeometry.BiharmonicCircle.angular_heat_power_bound
