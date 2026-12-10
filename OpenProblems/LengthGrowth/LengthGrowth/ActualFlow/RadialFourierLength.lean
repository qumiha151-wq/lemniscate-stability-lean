import LengthGrowth.ActualFlow.RadialLengthLimit
import LengthGrowth.ActualFlow.RadialWienerSeries
import Mathlib.Analysis.Calculus.SmoothSeries

noncomputable section
open Filter Topology
open LengthGrowth.ActualFlow
namespace LengthGrowth.RadialWiener

def radialWave (v y : ℝ) := axis (v*y)
def radialTerm (a : ℂ) (v y : ℝ) : ℝ := (a*radialWave v y).re
def radialTermSlope (a : ℂ) (v y : ℝ) : ℝ := ((v:ℂ)*Complex.I*a*radialWave v y).re

theorem radialTerm_deriv (a : ℂ) (v y : ℝ) :
    HasDerivAt (radialTerm a v) (radialTermSlope a v y) y := by
  have h := ((((hasDerivAt_id y).const_mul v).ofReal_comp.mul_const Complex.I).cexp).const_mul a
  apply (Complex.reCLM.hasFDerivAt.comp_hasDerivAt y h).congr_deriv
  simp only [radialTermSlope,radialWave,axis,Complex.reCLM_apply,id_eq, mul_one]
  congr 1
  ring

theorem radialTerm_bound (a : ℂ) (v y : ℝ) : |radialTerm a v y| ≤ ‖a‖ := by
  simpa only [radialTerm,radialWave,norm_mul,axis_norm,mul_one] using Complex.abs_re_le_norm (a*radialWave v y)

theorem radialTermSlope_bound (a : ℂ) (v y : ℝ) : |radialTermSlope a v y| ≤ |v| * ‖a‖ := by
  simpa only [radialTermSlope,radialWave,norm_mul,axis_norm,Complex.norm_I,Complex.norm_real,
    Real.norm_eq_abs,mul_one] using Complex.abs_re_le_norm ((v:ℂ)*Complex.I*a*radialWave v y)

def radialHeight {ι : Type*} (freq : ι → ℝ) (a : ι → ℂ) (y : ℝ) :=
  ∑' i,radialTerm (a i) (freq i) y
def radialSlope {ι : Type*} (freq : ι → ℝ) (a : ι → ℂ) (y : ℝ) :=
  ∑' i,radialTermSlope (a i) (freq i) y
def radialMass {ι : Type*} (freq : ι → ℝ) (a : ι → ℂ) := ∑'i,weight (freq i)*‖a i‖

theorem slope_reconstruction {ι : Type*} (freq : ι → ℝ) (a : ι → ℂ)
    (s : Summable (fun i => weight (freq i)*‖a i‖)) :
    Continuous (radialSlope freq a) ∧
    (∀ y, HasDerivAt (radialHeight freq a) (radialSlope freq a y) y) ∧
    ∀ y, |radialHeight freq a y| + |radialSlope freq a y| ≤ radialMass freq a := by
  have A : Summable (fun i => ‖a i‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun i => by unfold weight; nlinarith [mul_nonneg (abs_nonneg (freq i)) (norm_nonneg (a i))]) s
  have P : Summable (fun i => |freq i| * ‖a i‖) := Summable.of_nonneg_of_le
    (fun i => mul_nonneg (abs_nonneg _) (norm_nonneg _)) (fun i => by unfold weight; nlinarith [norm_nonneg (a i)]) s
  have AT (y : ℝ) : Summable (fun i => ‖radialTerm (a i) (freq i) y‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => radialTerm_bound _ _ _) A
  have PT (y : ℝ) : Summable (fun i => ‖radialTermSlope (a i) (freq i) y‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => radialTermSlope_bound _ _ _) P
  refine ⟨?_,?_,?_⟩
  · apply continuous_tsum _ P (fun i x => radialTermSlope_bound (a i) (freq i) x)
    intro i
    unfold radialTermSlope radialWave axis
    fun_prop
  · intro y
    exact hasDerivAt_tsum (g := fun i x => radialTerm (a i) (freq i) x)
      (g' := fun i x => radialTermSlope (a i) (freq i) x) P (fun i x => radialTerm_deriv _ _ _)
      (fun i x => radialTermSlope_bound _ _ _) ((AT 0).of_norm) y
  · intro y
    have h := (norm_tsum_le_tsum_norm (AT y)).trans ((AT y).tsum_le_tsum (fun i => radialTerm_bound _ _ _) A)
    have p := (norm_tsum_le_tsum_norm (PT y)).trans ((PT y).tsum_le_tsum (fun i => radialTermSlope_bound _ _ _) P)
    refine (add_le_add h p).trans_eq ?_
    rw [← A.tsum_add P]
    apply tsum_congr; intro i; unfold weight; ring

/-- Decay of the actual reconstructed Fourier slope norm implies the physical
length asymptotic of those curves, with no curvature or higher-norm hypothesis. -/
theorem fourier_length_limit {ι : Type*} (freq : ι → ℝ) (a : ℝ → ι → ℂ)
    {P K : ℝ} (period : 0 ≤ P) (R : ℝ → ℝ) (radius : ∀ t, 0 < R t)
    (scale : ∀ t, 0 < t → (R t)^4 = K+2*t)
    (s : ∀ t, Summable (fun i => weight (freq i)*‖a t i‖))
    (decay : Tendsto (fun t => radialMass freq (a t)) atTop (𝓝 0)) :
    Tendsto (fun t => materialLength (scalePosition (R t)
        (polarPosition (fun y => 1+radialHeight freq (a t) y))) P ^ 4 / t)
      atTop (𝓝 (2*P^4)) := by
  have reconstruction (t) := slope_reconstruction freq (a t) (s t)
  apply physical_length_limit period (fun t y => 1+radialHeight freq (a t) y)
    (fun t => radialSlope freq (a t)) R _ _ (fun t => (reconstruction t).1) radius scale _ decay
  · intro t x
    simpa using ((reconstruction t).2.1 x).const_add 1
  · intro t x _
    simpa using (reconstruction t).2.2 x

end LengthGrowth.RadialWiener
#print axioms LengthGrowth.RadialWiener.fourier_length_limit
