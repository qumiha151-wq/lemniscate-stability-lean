import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Tactic.LinearCombination
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Algebra.QuadraticDiscriminant

/-! Cauchy inequalities and the planar elastic stress. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Stress
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open Real MeasureTheory
open scoped Interval

theorem int_mul_sq_le {f g : ℝ → ℝ} {a b : ℝ}
    (hf : Continuous f) (hg : Continuous g) (hab : a ≤ b) :
    (∫ s in a..b, f s * g s)^2 ≤
      (∫ s in a..b, f s ^ 2) * (∫ s in a..b, g s ^ 2) := by
  let A := ∫ s in a..b, f s ^ 2
  let B := ∫ s in a..b, f s * g s
  let C := ∫ s in a..b, g s ^ 2
  have hpoly : ∀ t : ℝ, 0 ≤ C * (t*t) + (2*B)*t + A := by
    intro t
    have hpos : 0 ≤ ∫ s in a..b, (f s + t * g s)^2 :=
      intervalIntegral.integral_nonneg_of_forall hab (fun s => sq_nonneg _)
    have heq : (fun s => (f s + t*g s)^2) =
        (fun s => f s^2 + (2*t)*(f s*g s) + (t*t)*(g s^2)) := by
      funext s
      ring
    rw [heq, intervalIntegral.integral_add,
      intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hpos
    · dsimp [A, B, C]
      nlinarith
    · exact (hf.pow 2).intervalIntegrable _ _
    · exact ((hf.mul hg).const_mul (2*t)).intervalIntegrable _ _
    · exact ((hf.pow 2).add ((hf.mul hg).const_mul (2*t))).intervalIntegrable _ _
    · exact ((hg.pow 2).const_mul (t*t)).intervalIntegrable _ _
  have hdisc := discrim_le_zero hpoly
  dsimp [discrim] at hdisc
  change B^2 ≤ A*C
  nlinarith

theorem int_abs_mul_le {f g : ℝ → ℝ} {a b : ℝ}
    (hf : Continuous f) (hg : Continuous g) (hab : a ≤ b) :
    (∫ s in a..b, |f s * g s|) ≤
      Real.sqrt (∫ s in a..b, f s ^ 2) * Real.sqrt (∫ s in a..b, g s ^ 2) := by
  have h := int_mul_sq_le hf.abs hg.abs hab
  simp only [sq_abs] at h
  have hA := intervalIntegral.integral_nonneg_of_forall (μ := volume) hab (fun s => sq_nonneg (f s))
  have hB := intervalIntegral.integral_nonneg_of_forall (μ := volume) hab (fun s => sq_nonneg (g s))
  have hI := intervalIntegral.integral_nonneg_of_forall (μ := volume) hab
    (fun s => abs_nonneg (f s*g s))
  have hAs := Real.sq_sqrt hA
  have hBs := Real.sq_sqrt hB
  have hAB : (Real.sqrt (∫ s in a..b, f s^2) *
      Real.sqrt (∫ s in a..b, g s^2))^2 =
      (∫ s in a..b, f s^2)*(∫ s in a..b, g s^2) := by
    rw [mul_pow, hAs, hBs]
  have hn := mul_nonneg (Real.sqrt_nonneg (∫ s in a..b, f s^2))
    (Real.sqrt_nonneg (∫ s in a..b, g s^2))
  rw [show (fun s => |f s| * |g s|) = (fun s => |f s*g s|) by
    funext s; exact (abs_mul _ _).symm] at h
  nlinarith

theorem sq_mass {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : Continuous f) :
    (∫ x in a..b, |f x|)^2 ≤ (b-a) * (∫ x in a..b, f x ^ 2) := by
  simpa only [one_pow,intervalIntegral.integral_const,smul_eq_mul,mul_one,one_mul,sq_abs]
    using int_mul_sq_le (continuous_const (y := (1:ℝ))) hf.abs hab

theorem sq_mono {f : ℝ → ℝ} {a b c d : ℝ} (hf : Continuous f) (hac : a ≤ c)
    (hcd : c ≤ d) (hdb : d ≤ b) :
    (∫ x in c..d, f x ^ 2) ≤ ∫ x in a..b, f x ^ 2 :=
  intervalIntegral.integral_mono_interval hac hcd hdb
    (Eventually.of_forall fun _ => sq_nonneg _) ((hf.pow 2).intervalIntegrable _ _)

end

section

open Real MeasureTheory
open scoped Interval

/-- A C² real function on the line. All integrals in the local result
only involve its values and derivatives on the stated arc. -/
structure Jet where
  k : ℝ → ℝ
  dk : ℝ → ℝ
  ddk : ℝ → ℝ
  d0 : ∀ x, HasDerivAt k (dk x) x
  d1 : ∀ x, HasDerivAt dk (ddk x) x
  c2 : Continuous ddk

namespace Jet
variable (p : Jet)

def F (x : ℝ) := p.ddk x + p.k x^3/2
def energy (r : ℝ) := (∫ x in (0:ℝ)..r, p.k x ^ 2) / 2
def diss (r : ℝ) := ∫ x in (0:ℝ)..r, p.F x ^ 2

def θ (s : ℝ) := ∫ x in (0:ℝ)..s, p.k x
def T (s : ℝ) := Complex.exp ((p.θ s:ℂ)*Complex.I)
def N (s : ℝ) := Complex.I * p.T s
def V (s : ℝ) := ((p.k s:ℂ)^2/2 + Complex.I * (p.dk s:ℂ))*p.T s

theorem ck : Continuous p.k := continuous_iff_continuousAt.mpr fun s => (p.d0 s).continuousAt
theorem cdk : Continuous p.dk := continuous_iff_continuousAt.mpr fun s => (p.d1 s).continuousAt
theorem cF : Continuous p.F := p.c2.add ((p.ck.pow 3).div_const 2)

theorem T_unit (x : ℝ) : ‖p.T x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
theorem N_unit (x : ℝ) : ‖p.N x‖ = 1 := by rw [N,norm_mul,Complex.norm_I,p.T_unit,one_mul]

theorem θ_deriv (x : ℝ) : HasDerivAt p.θ (p.k x) x :=
  intervalIntegral.integral_hasDerivAt_right (p.ck.intervalIntegrable ..)
    (p.ck.stronglyMeasurableAtFilter _ _) p.ck.continuousAt

theorem T_deriv (x : ℝ) : HasDerivAt p.T ((p.k x:ℂ)*p.N x) x := by
  refine (((p.θ_deriv x).ofReal_comp.mul_const Complex.I).cexp).congr_deriv ?_
  unfold N T
  ring

theorem N_deriv (x : ℝ) : HasDerivAt p.N (-(p.k x:ℂ)*p.T x) x := by
  refine ((p.T_deriv x).const_mul Complex.I).congr_deriv ?_
  unfold N
  linear_combination ((p.k x:ℂ)*p.T x) * Complex.I_sq

theorem cT : Continuous p.T := continuous_iff_continuousAt.mpr fun s => (p.T_deriv s).continuousAt
theorem cN : Continuous p.N := continuous_iff_continuousAt.mpr fun s => (p.N_deriv s).continuousAt

theorem V_deriv (x : ℝ) : HasDerivAt p.V ((p.F x:ℂ)*p.N x) x := by
  have h := ((((p.d0 x).ofReal_comp.pow 2).div_const (2:ℂ)).add
    ((p.d1 x).ofReal_comp.const_mul Complex.I)).mul (p.T_deriv x)
  refine h.congr_deriv ?_
  simp only [Pi.add_apply,Pi.pow_apply,N,F]
  push_cast
  norm_num
  linear_combination ((p.dk x:ℂ)*(p.k x:ℂ)*p.T x) * Complex.I_sq

theorem V_norm (s : ℝ) : ‖p.V s‖^2 = p.dk s^2 + p.k s^4/4 := by
  rw [V,norm_mul,p.T_unit,mul_one,Complex.sq_norm,Complex.normSq_apply]
  simp [Complex.div_ofNat_re,Complex.div_ofNat_im,pow_two]
  ring

theorem V_change {a b : ℝ} (h : a ≤ b) :
    ‖p.V b - p.V a‖ ≤ ∫ x in a..b, |p.F x| := by
  have cf : Continuous (fun x => (p.F x:ℂ)*p.N x) :=
    (Complex.continuous_ofReal.comp p.cF).mul p.cN
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => p.V_deriv u)
    (cf.intervalIntegrable _ _)]
  simpa only [norm_mul,p.N_unit,mul_one,Complex.norm_real,Real.norm_eq_abs] using
    intervalIntegral.norm_integral_le_integral_norm (f := fun x => (p.F x:ℂ)*p.N x) (μ := volume) h

end Jet

end

end MigrationGeometry.Stress
