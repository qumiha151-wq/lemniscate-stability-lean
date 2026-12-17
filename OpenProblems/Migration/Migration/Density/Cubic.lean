import Migration.Density.Equations
import Migration.Density.Lap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! A regular integral formula at the turn, including differentiability. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Density
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open Real MeasureTheory
open scoped Interval

/-- The fixed frequency and the three right hand sides. A common
multiplier on the data will allow homogeneous and inhomogeneous
shooting with the same coefficients. -/
structure Chart where
  d : ℝ
  om : ℂ
  G : ℝ → ℂ
  J : ℝ → ℂ
  P : ℝ → ℂ
  positive : 0<d
  thin : d≤1/2
  shift : om.re=1/2
  cg : Continuous G
  cj : Continuous J
  cp : Continuous P

namespace Chart
variable (w : Chart)

theorem pm (x : ℝ) : w.d^2 ≤ mass w.d x := by
  unfold mass
  exact le_add_of_nonneg_left (mul_nonneg
    (by nlinarith [w.positive,w.thin]) (sq_nonneg _))

theorem positive_m (x : ℝ) : 0<mass w.d x := (sq_pos_of_pos w.positive).trans_le (w.pm x)

theorem nz (x : ℝ) : wm w.d x ≠ 0 := by
  rw [←cast_mass]
  exact Complex.ofReal_ne_zero.mpr (w.positive_m x).ne'

theorem cm : Continuous (wm w.d) := by
  have c : Continuous (mass w.d) :=
    (continuous_const.mul (continuous_sin.pow 2)).add continuous_const
  exact (show (fun x => (mass w.d x:ℂ))=wm w.d from funext (cast_mass w.d)) ▸
    Complex.continuous_ofReal.comp c

theorem norm_m (x : ℝ) : w.d^2 ≤ ‖wm w.d x‖ ∧ ‖wm w.d x‖≤1 := by
  rw [←cast_mass,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (w.positive_m x)]
  refine ⟨w.pm x,?_⟩
  unfold mass
  nlinarith [mul_le_mul_of_nonneg_left (sin_sq_le_one x)
    (show 0≤1-w.d^2 by nlinarith [w.positive,w.thin])]

end Chart

namespace Cubic
open Real

def base (x : ℝ) := max (1/2) (sinc x)

theorem positive (x : ℝ) : 0 < base x :=
  lt_of_lt_of_le (by norm_num) (le_max_left _ _)

theorem continuous_base : Continuous base := continuous_const.max Real.continuous_sinc

theorem inside {x : ℝ} (hx : |x|≤π/2) : 1/2<sinc x := by
  by_cases h : x=0
  · rw [h,sinc_zero]
    norm_num
  rw [sinc_of_ne_zero h]
  have k : 1/2<2/π := (lt_div_iff₀ pi_pos).mpr (by linarith [pi_lt_four])
  rcases lt_or_gt_of_ne h with a|a
  · rw [lt_div_iff_of_neg a]
    exact (sin_le_mul (abs_le.mp hx).1 a.le).trans_lt (mul_lt_mul_of_neg_right k a)
  · rw [lt_div_iff₀ a]
    exact (mul_lt_mul_of_pos_right k a).trans_le (mul_le_sin a.le (abs_le.mp hx).2)

theorem sin_prod (x : ℝ) : x*sinc x = sin x := by
  by_cases h : x=0
  · simp [h]
  rw [sinc_of_ne_zero h,mul_div_cancel₀ _ h]

end Cubic

end

section

open Real MeasureTheory
open scoped Interval
namespace Cubic

def ker (g : ℝ → ℂ) (x t : ℝ) : ℂ :=
    (t:ℂ)^2*(Real.sinc (t*x):ℂ)^2*g (t*x)

def lift (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  (∫ t in (0:ℝ)..1, ker g x t)/(base x:ℂ)^3

def primitive (g : ℝ → ℂ) (x : ℝ) :=
  ∫ u in (0:ℝ)..x, si u^2*g u

theorem cker {g : ℝ → ℂ} (h : Continuous g) :
    Continuous (Function.uncurry (ker g)) := by
  have z : Continuous (fun u : ℝ × ℝ => u.2*u.1) := continuous_snd.mul continuous_fst
  exact (((Complex.continuous_ofReal.comp continuous_snd).pow 2).mul
    ((Complex.continuous_ofReal.comp (Real.continuous_sinc.comp z)).pow 2)).mul (h.comp z)

theorem clift {g : ℝ → ℂ} (h : Continuous g) : Continuous (lift g) :=
  (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ:=volume) (cker h) 0 1).div ((Complex.continuous_ofReal.comp continuous_base).pow 3)
    (fun x => pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr (positive x).ne'))

theorem cprimitive {g : ℝ → ℂ} (h : Continuous g) (x : ℝ) :
    HasDerivAt (primitive g) (si x^2*g x) x := by
  have c : Continuous (fun u => si u^2*g u) :=
    ((Complex.continuous_ofReal.comp continuous_sin).pow 2).mul h
  exact intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 x)
    (c.stronglyMeasurableAtFilter _ _) c.continuousAt

theorem zero (g : ℝ → ℂ) : lift g 0 = g 0/3 := by
  have b : base 0=1 := by simp [base];norm_num
  have a : ker g 0=fun t : ℝ => ((t^2:ℝ):ℂ)*g 0 := by
    funext t
    simp [ker]
  rw [lift,b,a,intervalIntegral.integral_mul_const,intervalIntegral.integral_ofReal,
    integral_pow]
  norm_num
  ring

theorem away (g : ℝ → ℂ) {x : ℝ} (h : 1/2 < sinc x) :
    si x^3*lift g x=primitive g x := by
  have nz : (base x:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (positive x).ne'
  have eq : si x=(x:ℂ)*base x := by
    rw [base,max_eq_right h.le,si,←Complex.ofReal_mul,sin_prod]
  have a := intervalIntegral.smul_integral_comp_mul_right (a:=0) (b:=1)
    (fun u : ℝ => si u^2*g u) x
  rw [one_mul,zero_mul,Complex.real_smul] at a
  rw [primitive,←a,eq,lift,mul_pow,mul_assoc,mul_div_cancel₀ _ (pow_ne_zero 3 nz),
    ←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul]
  congr 1
  funext t
  unfold ker si
  rw [←sin_prod (t*x)]
  push_cast
  ring
end Cubic

end

section

open Real MeasureTheory
open scoped Interval
namespace Cubic

variable {g h : ℝ → ℂ} {x t D : ℝ}

theorem kernel_norm (ht : t∈Ioc (0:ℝ) 1) : ‖(t:ℂ)^2*(sinc (t*x):ℂ)^2‖ ≤ 1 := by
  rw [norm_mul,norm_pow,norm_pow,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs]
  exact mul_le_one₀ (pow_le_one₀ (abs_nonneg _) (by rw [abs_of_pos ht.1];exact ht.2))
    (sq_nonneg _) (pow_le_one₀ (abs_nonneg _) (abs_sinc_le_one _))

theorem iker (a : Continuous g) (x : ℝ) : IntervalIntegrable (ker g x) volume 0 1 := by
  have l : Continuous (fun t : ℝ => (x,t)) := continuous_const.prodMk continuous_id
  have h := (cker a).comp l
  change Continuous (ker g x) at h
  exact h.intervalIntegrable _ _

theorem lip (cg : Continuous g) (ch : Continuous h) (p : 0≤D)
    (b : ∀ u, |u|≤|x| → ‖g u-h u‖≤D) :
    ‖lift g x-lift h x‖≤8*D := by
  have a : ‖∫ t in (0:ℝ)..1, ker g x t-ker h x t‖ ≤ D*|1-(0:ℝ)| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [uIoc_of_le zero_le_one] at ht
    have r : |t*x| ≤ |x| := by
      rw [abs_mul,abs_of_pos ht.1]
      exact mul_le_of_le_one_left (abs_nonneg _) ht.2
    rw [ker,ker,←mul_sub,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (kernel_norm ht)).trans (b _ r)
  rw [sub_zero,abs_one,mul_one,intervalIntegral.integral_sub (iker cg x) (iker ch x)] at a
  rw [lift,lift,←sub_div,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (positive x),div_le_iff₀ (pow_pos (positive x) _)]
  have m : 1/2≤base x := le_max_left _ _
  linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) m 3) p]
end Cubic

end

section

open Real MeasureTheory
open scoped Interval

namespace Cubic

variable {g : ℝ → ℂ}

theorem product_at_zero (c : Continuous g) :
    HasDerivAt (fun x => si x*g x) (g 0) 0 := by
  have a := (dsi 0).tendsto_slope_zero
  have d := a.mul (c.continuousAt (x:=0) |>.tendsto.mono_left nhdsWithin_le_nhds)
  simp only [zero_add,co,Real.cos_zero,Complex.ofReal_one,one_mul,show si 0=0 by simp [si],
    sub_zero] at d
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simpa only [zero_add,show si 0=0 by simp [si],zero_mul,sub_zero,smul_mul_assoc] using d

theorem differentiated (c : Continuous g) (x : ℝ) (hx : |x|≤π/2) :
    HasDerivAt (fun u => si u*lift g u) (g x-2*co x*lift g x) x := by
  by_cases h : x=0
  · subst x
    convert product_at_zero (clift c) using 1
    rw [zero,co,cos_zero,Complex.ofReal_one]
    ring
  have k := inside hx
  have nz : si x ≠ 0 := by
    rw [si,←sin_prod]
    exact Complex.ofReal_ne_zero.mpr (mul_ne_zero h (lt_trans (by norm_num) k).ne')
  have local_eq : (fun u => si u*lift g u) =ᶠ[𝓝 x] (fun u => primitive g u/si u^2) := by
    filter_upwards [Real.continuous_sinc.continuousAt.eventually
        (Ioi_mem_nhds k), (dsi x).continuousAt.eventually_ne nz] with u b ne
    rw [←away g b,eq_div_iff (pow_ne_zero 2 ne)]
    ring
  apply HasDerivAt.congr_of_eventuallyEq _ local_eq
  have e := (cprimitive c x).div ((dsi x).pow 2) (pow_ne_zero 2 nz)
  convert e using 1 <;> try rfl
  rw [←away g k,Pi.pow_apply]
  field_simp
  ring

end Cubic

end

end MigrationGeometry.Density
