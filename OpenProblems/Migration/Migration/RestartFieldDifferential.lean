import Migration.RestartFieldProduct
import Mathlib.Analysis.Calculus.SmoothSeries

noncomputable section
open Set
namespace MigrationGeometry.RestartDuhamel.Field
variable {h : ℝ}

theorem field_joint_continuous (a : Spectrum h) :
    Continuous (fun p : Icc (0:ℝ) h × ℝ=>field a p.1 p.2) := by
  apply continuous_tsum (f:=fun n (p:Icc (0:ℝ) h × ℝ)=>term a p.1 p.2 n)
    (u:=fun n=>‖a n‖) _ (abs_summable a) (fun n p=>term_le a p.1 p.2 n)
  intro n
  exact ((a n).continuous.comp continuous_fst).mul (by dsimp [wave];fun_prop)

theorem wave_hasDerivAt (n : ℤ) (s : ℝ) :
    HasDerivAt (wave n) ((Complex.I*(n:ℂ))*wave n s) s := by
  have d:=((((hasDerivAt_id (s:ℂ)).const_mul (n:ℂ)).mul_const Complex.I).cexp).comp_ofReal
  convert d using 1
  · funext z
    simp [wave]
  · unfold wave
    push_cast
    simp only [id_eq]
    ring

/-- The derivative sequence and the original sequence are both summable
in the path norm, so differentiation is valid even at launch time. -/
theorem field_hasDerivAt (a b : Spectrum h) (t : Icc (0:ℝ) h)
    (coef : ∀n:ℤ, b n t=(Complex.I*(n:ℂ))*a n t) (s : ℝ) :
    HasDerivAt (field a t) (field b t s) s := by
  apply hasDerivAt_tsum (u:=fun n=>‖b n‖) (g':=fun n z=>term b t z n)
    (g:=fun n z=>term a t z n) (abs_summable b) _ (fun n z=>term_le b t z n)
    (y₀:=(0:ℝ)) ((term_summable a t 0).of_norm)
  intro n z
  apply ((wave_hasDerivAt n z).const_mul (a n t)).congr_deriv
  simp only [term,coef]
  ring

def plainSymbol (n : ℤ) : ℂ := ((1/(1+(n:ℝ)^2):ℝ):ℂ)

private theorem plain_small (n : ℤ) : ‖plainSymbol n‖≤1 := by
  rw [plainSymbol,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact div_le_self zero_le_one (by nlinarith [sq_nonneg (n:ℝ)])

def angleSpectrum (x:Spectrum h) := multiplier plainSymbol plain_small x
def tangentRate (x:Spectrum h) := multiplier firstSymbol firstSmall x
def secondRate (x:Spectrum h) := multiplier secondSymbol secondSmall x

theorem angle_field (x:Spectrum h) (t:Icc (0:ℝ) h) (s:ℝ) :
    field (angleSpectrum x) t s=AngularReality.reconstructedAngle x t s := by
  apply tsum_congr;intro n
  change (plainSymbol n*x n t)*wave n s=_
  unfold plainSymbol wave AngularReality.angleTerm
  push_cast
  ring

theorem first_angle_deriv (x:Spectrum h) (t:Icc (0:ℝ) h) (s:ℝ) :
    HasDerivAt (AngularReality.reconstructedAngle x t) (field (tangentRate x) t s) s := by
  rw [←show field (angleSpectrum x) t=AngularReality.reconstructedAngle x t from funext (angle_field x t)]
  apply field_hasDerivAt
  intro n
  change firstSymbol n*x n t=(Complex.I*(n:ℂ))*(plainSymbol n*x n t)
  unfold firstSymbol plainSymbol
  push_cast
  ring

theorem second_angle_deriv (x:Spectrum h) (t:Icc (0:ℝ) h) (s:ℝ) :
    HasDerivAt (field (tangentRate x) t) (field (secondRate x) t s) s := by
  apply field_hasDerivAt
  intro n
  change secondSymbol n*x n t=(Complex.I*(n:ℂ))*(firstSymbol n*x n t)
  have id : (Complex.I*(n:ℂ))*firstSymbol n = secondSymbol n := by
    calc
      _ = Complex.I^2*((n:ℂ)^2/(1+(n:ℂ)^2)) := by unfold firstSymbol;push_cast;ring
      _ = _ := by unfold secondSymbol;push_cast;rw [Complex.I_sq];ring
  rw [←id,mul_assoc]

end MigrationGeometry.RestartDuhamel.Field
#print axioms MigrationGeometry.RestartDuhamel.Field.first_angle_deriv
#print axioms MigrationGeometry.RestartDuhamel.Field.second_angle_deriv
