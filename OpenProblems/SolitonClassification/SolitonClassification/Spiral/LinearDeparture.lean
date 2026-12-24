import SolitonClassification.Spiral.InflectionCount
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Positive bounded response for the linear radial departure -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Spiral

section
namespace Kernel
variable {x s t : ℝ}

def weight (x : ℝ) := Real.exp (-x^4/4)
def moment (n : ℕ) (x : ℝ) := x^n*weight x
def sine (n : ℕ) (s x : ℝ) := moment n x * Real.sin (s*x)
def cosine (n : ℕ) (s x : ℝ) := moment n x * Real.cos (s*x)
def S (n : ℕ) (s : ℝ) := ∫ x in Ioi (0:ℝ), sine n s x
def C (n : ℕ) (s : ℝ) := ∫ x in Ioi (0:ℝ), cosine n s x

theorem weight_pos (x : ℝ) : 0<weight x := Real.exp_pos _
theorem weight_c : Continuous weight := by unfold weight; fun_prop

theorem int (n : ℕ) : IntegrableOn (moment n) (Ioi (0:ℝ)) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p:=↑(4:ℕ)) (s:=↑n) (b:=1/4)
    (by linarith only [Nat.cast_nonneg (α:=ℝ) n]) (by norm_num) (by norm_num)
  simp only [Real.rpow_natCast] at h
  have m : moment n = fun x : ℝ => x^n * Real.exp (-(1/4)*x^4) := by
    ext x
    unfold moment weight
    ring_nf
  rwa [m]

theorem nn (n : ℕ) (u : 0≤x) : 0≤moment n x :=
  mul_nonneg (pow_nonneg u _) (weight_pos _).le

theorem sin_le (n : ℕ) (s : ℝ) (u : 0≤x) : ‖sine n s x‖ ≤ moment n x := by
  rw [sine,norm_mul,Real.norm_eq_abs,abs_of_nonneg (nn _ u),Real.norm_eq_abs]
  exact mul_le_of_le_one_right (nn _ u) (Real.abs_sin_le_one _)

theorem cos_le (n : ℕ) (s : ℝ) (u : 0≤x) : ‖cosine n s x‖ ≤ moment n x := by
  rw [cosine,norm_mul,Real.norm_eq_abs,abs_of_nonneg (nn _ u),Real.norm_eq_abs]
  exact mul_le_of_le_one_right (nn _ u) (Real.abs_cos_le_one _)

theorem sint (n : ℕ) (s : ℝ) : IntegrableOn (sine n s) (Ioi (0:ℝ)) :=
  (int n).mono' (by unfold sine moment weight; exact (by fun_prop : Continuous _).aestronglyMeasurable)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x h; exact sin_le n s (le_of_lt h))

theorem cint (n : ℕ) (s : ℝ) : IntegrableOn (cosine n s) (Ioi (0:ℝ)) :=
  (int n).mono' (by unfold cosine moment weight; exact (by fun_prop : Continuous _).aestronglyMeasurable)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x h; exact cos_le n s (le_of_lt h))

end Kernel

end

/-! ## Differentiating quartic Fourier moments under the integral -/

section
namespace Kernel
variable {x s t : ℝ}

theorem dS (n : ℕ) (s : ℝ) : HasDerivAt (S n) (C (n+1) s) s := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=sine n) (F':=cosine (n+1)) (s:=univ) (x₀:=s) (bound:=moment (n+1))
    univ_mem (Eventually.of_forall (fun t => (sint n t).aestronglyMeasurable))
    (sint n s) (cint _ s).aestronglyMeasurable ?_ (int _) ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x h t _
    exact cos_le _ t (le_of_lt h)
  · refine Eventually.of_forall (fun x t _ => ?_)
    apply ((((hasDerivAt_id' t).mul_const x).sin).const_mul (moment n x)).congr_deriv
    unfold cosine moment
    ring

theorem dC (n : ℕ) (s : ℝ) : HasDerivAt (C n) (-S (n+1) s) s := by
  rw [S,←integral_neg]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=cosine n) (F':=fun t x => -sine (n+1) t x) (s:=univ) (x₀:=s) (bound:=moment (n+1))
    univ_mem (Eventually.of_forall (fun t => (cint n t).aestronglyMeasurable))
    (cint n s) (sint _ s).neg.aestronglyMeasurable ?_ (int _) ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x h t _
    rw [norm_neg]
    exact sin_le _ t (le_of_lt h)
  · refine Eventually.of_forall (fun x t _ => ?_)
    apply ((((hasDerivAt_id' t).mul_const x).cos).const_mul (moment n x)).congr_deriv
    unfold sine moment
    ring

@[simp] theorem zero (n : ℕ) : S n 0=0 := by simp [S,sine]

theorem dweight (x : ℝ) : HasDerivAt weight (-moment 3 x) x := by
  apply (((((hasDerivAt_id' x).pow 4).neg).div_const 4).exp).congr_deriv
  simp only [moment,weight,Pi.neg_apply,Pi.pow_apply]
  ring

theorem tail : Tendsto weight atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => x^4/4) atTop atTop :=
    (tendsto_pow_atTop (show (4:ℕ)≠0 by decide)).atTop_div_const (by norm_num)
  change Tendsto (fun x : ℝ => Real.exp (-x^4/4)) atTop (𝓝 0)
  simpa only [Function.comp_def,neg_div] using Real.tendsto_exp_neg_atTop_nhds_zero.comp h

end Kernel

end

/-! ## The positive-integrand identity for the linear departure -/

section
namespace Kernel
variable {x s t : ℝ}

theorem tail_cos (s : ℝ) :
    Tendsto (fun x => weight x * Real.cos (s*x)) atTop (𝓝 0) := by
  apply squeeze_zero_norm _ tail
  intro x
  rw [norm_mul,Real.norm_eq_abs,abs_of_pos (weight_pos _),Real.norm_eq_abs]
  exact mul_le_of_le_one_right (weight_pos x).le (Real.abs_cos_le_one _)

theorem identity (s : ℝ) : C 3 s+s*S 0 s=1 := by
  let f := fun x => -(cosine 3 s x+s*sine 0 s x)
  have i : IntegrableOn f (Ioi 0) := ((cint 3 s).add ((sint 0 s).const_mul s)).neg
  have d (x : ℝ) : HasDerivAt (fun y => weight y*Real.cos (s*y)) (f x) x := by
    apply ((dweight x).mul (((hasDerivAt_id' x).const_mul s).cos)).congr_deriv
    unfold f sine cosine moment
    ring
  have m := integral_Ioi_of_hasDerivAt_of_tendsto' (a:=0) (fun x _ => d x) i (tail_cos s)
  unfold f at m
  rw [integral_neg,integral_add (cint 3 s) ((sint 0 s).const_mul s),integral_const_mul] at m
  simp only [weight,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,neg_zero,
    zero_div,Real.exp_zero,mul_zero,Real.cos_zero,mul_one,zero_sub] at m
  exact neg_inj.mp m

theorem curvature (s : ℝ) : s*S 0 s =
    ∫ x in Ioi (0:ℝ), moment 3 x * (1-Real.cos (s*x)) := by
  have c : C 3 0=1 := by simpa using identity 0
  have f : ∀ x, moment 3 x * (1-Real.cos (s*x))=cosine 3 0 x-cosine 3 s x := by
    intro x
    simp [cosine,mul_sub]
  simp_rw [f]
  rw [integral_sub (cint 3 0) (cint 3 s)]
  change s*S 0 s=C 3 0-C 3 s
  linarith only [identity s,c]

theorem bounded (s : ℝ) : |S 0 s| ≤ ∫ x in Ioi (0:ℝ), moment 0 x := by
  rw [← Real.norm_eq_abs,S]
  refine (norm_integral_le_integral_norm _).trans ?_
  exact integral_mono_ae (sint 0 s).norm (int 0)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x h; exact sin_le 0 s (le_of_lt h))

end Kernel

end

/-! ## Strict positivity and the third-order inhomogeneous equation -/

section
namespace Kernel
variable {x s t : ℝ}

theorem halfline_pos {f : ℝ → ℝ} (c : Continuous f)
    (i : IntegrableOn f (Ioi 0)) (h : ∀ t : ℝ, 0<t → 0≤f t)
    (u : 0<x) (p : 0<f x) : 0 < ∫ t in Ioi (0:ℝ), f t := by
  have e : 0 ≤ᵐ[volume.restrict (Ioi 0)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t a
    exact h t a
  rw [integral_pos_iff_support_of_nonneg_ae e i,Measure.restrict_apply' measurableSet_Ioi]
  exact (c.isOpen_support.inter isOpen_Ioi).measure_pos _ ⟨x,p.ne',u⟩

theorem positive (u : 0<s) : 0<S 0 s := by
  apply pos_of_mul_pos_right _ u.le
  rw [curvature]
  have j := Real.pi_pos
  have p : 0<π/s := div_pos j u
  refine halfline_pos (by unfold moment weight; fun_prop) ?_
    (fun t a => mul_nonneg (nn _ a.le) (sub_nonneg.mpr (Real.cos_le_one _))) p ?_
  · have e : (fun x => moment 3 x * (1-Real.cos (s*x))) =
        (fun x => moment 3 x - cosine 3 s x) := by ext x; simp [mul_sub,cosine]
    rw [e]
    exact (int 3).sub (cint 3 s)
  · rw [mul_div_cancel₀ _ u.ne',Real.cos_pi]
    unfold moment
    exact mul_pos (mul_pos (pow_pos p _) (weight_pos _)) (by norm_num)

theorem initial_slope : 0<C 1 0 := by
  refine halfline_pos (by unfold cosine moment weight; fun_prop) (cint 1 0)
    (fun t a => ?_) zero_lt_one ?_
  · simpa [cosine] using nn 1 a.le
  · simpa [cosine,moment] using weight_pos 1

/-- The bounded linear comparison with zero curvature and zero force at zero. -/
def H := S 0
def V := C 1
def F (s : ℝ) := -S 2 s

@[simp] theorem H0 : H 0=0 := zero _
@[simp] theorem F0 : F 0=0 := by simp [F]
theorem dH (s : ℝ) : HasDerivAt H (V s) s := dS 0 _
theorem dV (s : ℝ) : HasDerivAt V (F s) s := dC 1 _
theorem dF (s : ℝ) : HasDerivAt F (s*H s-1) s := by
  apply (dS 2 s).neg.congr_deriv
  change -C 3 s=s*S 0 s-1
  linarith only [identity s]

end Kernel

end

end Spiral

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Spiral.Kernel.int
#print axioms ClosedSimilarity.Limits.Spiral.Kernel.sint
#print axioms ClosedSimilarity.Limits.Spiral.Kernel.cint
#print axioms ClosedSimilarity.Limits.Spiral.Kernel.dS
#print axioms ClosedSimilarity.Limits.Spiral.Kernel.dC
#print axioms ClosedSimilarity.Limits.Spiral.Kernel.dweight
#print axioms ClosedSimilarity.Limits.Spiral.Kernel.tail
#print axioms ClosedSimilarity.Limits.Spiral.Kernel.identity
#print axioms ClosedSimilarity.Limits.Spiral.Kernel.curvature
#print axioms ClosedSimilarity.Limits.Spiral.Kernel.bounded
#print axioms ClosedSimilarity.Limits.Spiral.Kernel.positive
#print axioms ClosedSimilarity.Limits.Spiral.Kernel.initial_slope
#print axioms ClosedSimilarity.Limits.Spiral.Kernel.dF
