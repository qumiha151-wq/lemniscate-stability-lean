import Migration.BiharmonicTraceBound
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

noncomputable section
open MeasureTheory AddCircle
namespace MigrationGeometry.BiharmonicCircle

variable [Fact (0<2*Real.pi)]

def angleTerm (m : ℕ) (t : ℝ) (f : CircleL2 (2*Real.pi)) (k : ℤ) (x : ℝ) : ℂ :=
  (derivSymbol m t k*fourierCoeff f k)*fourier k (x : AddCircle (2*Real.pi))

def angleSeries (m : ℕ) (t : ℝ) (f : CircleL2 (2*Real.pi)) (x : ℝ) : ℂ :=
  ∑' k,angleTerm m t f k x

private theorem term_norm (m : ℕ) (t : ℝ) (f : CircleL2 (2*Real.pi)) (k : ℤ) (x : ℝ) :
    ‖angleTerm m t f k x‖=‖derivSymbol m t k‖*‖fourierCoeff f k‖ := by
  rw [angleTerm,norm_mul,norm_mul,fourier_apply,Circle.norm_coe,mul_one]

private theorem summable_majorant (m : ℕ) {t : ℝ} (ht : 0<t) (f : CircleL2 (2*Real.pi)) :
    Summable (fun k : ℤ=>‖derivSymbol m t k‖*‖fourierCoeff f k‖) := by
  have h:=(lp.tsum_mul_le_mul_norm (by simpa using Real.HolderConjugate.two_two)
    (multiplierVector m ht) (fourierBasis.repr f)).1
  simpa [multiplierVector,fourierBasis_repr] using h

private theorem term_derivative (m : ℕ) (t : ℝ) (f : CircleL2 (2*Real.pi)) (k : ℤ) (x : ℝ) :
    HasDerivAt (angleTerm m t f k) (angleTerm (m+1) t f k x) x := by
  apply ((hasDerivAt_fourier (2*Real.pi) k x).const_mul (derivSymbol m t k*fourierCoeff f k)).congr_deriv
  unfold angleTerm derivSymbol
  push_cast
  rw [pow_succ]
  have hpi : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  ring

theorem angleSeries_hasDerivAt (m : ℕ) {t : ℝ} (ht : 0<t) (f : CircleL2 (2*Real.pi)) (x : ℝ) :
    HasDerivAt (angleSeries m t f) (angleSeries (m+1) t f x) x := by
  apply hasDerivAt_tsum (summable_majorant (m+1) ht f) (term_derivative m t f)
    (fun k y=>(term_norm (m+1) t f k y).le) (y₀:=(0:ℝ))
  apply Summable.of_norm
  simpa only [term_norm] using summable_majorant m ht f

theorem iteratedDeriv_angleSeries (m : ℕ) {t : ℝ} (ht : 0<t) (f : CircleL2 (2*Real.pi)) :
    iteratedDeriv m (angleSeries 0 t f)=angleSeries m t f := by
  induction m with
  | zero => simp only [iteratedDeriv_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    exact funext fun x=>(angleSeries_hasDerivAt n ht f x).deriv

theorem angular_derivative_power_bound (m : ℕ) {t : ℝ} (ht : 0<t) (hsmall : t≤1)
    (f : CircleL2 (2*Real.pi)) (x : ℝ) :
    ‖iteratedDeriv m (angleSeries 0 t f) x‖ ≤ heatConstant m*t^(-((2*(m:ℝ)+1)/8))*‖f‖ := by
  obtain ⟨g,gs,hg⟩:=angular_heat_power_bound m ht hsmall f
  have value := ((ContinuousMap.evalCLM ℂ (x:AddCircle (2*Real.pi))).hasSum gs).tsum_eq
  have eqn : angleSeries m t f x=g (x : AddCircle (2*Real.pi)) := by
    simpa only [angleSeries,angleTerm,ContinuousMap.evalCLM_apply,ContinuousMap.smul_apply,
      smul_eq_mul] using value
  rw [iteratedDeriv_angleSeries m ht f,eqn]
  exact (g.norm_coe_le_norm _).trans hg

end MigrationGeometry.BiharmonicCircle
#print axioms MigrationGeometry.BiharmonicCircle.angular_derivative_power_bound
