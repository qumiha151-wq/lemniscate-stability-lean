import LengthGrowth.LongChords.DevelopmentEquation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # From the angle equation to the exact transfer minimum -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace LengthGrowth
namespace LongChords

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Test
variable (c : ClosedFrenetCurve)


def heading (a s : ℝ) := (c.tangent a).arg + ∫ x in a..s, c.curvature x

theorem heading_deriv (a s : ℝ) : HasDerivAt (heading c a) (c.curvature s) s := by
  apply HasDerivAt.const_add
  exact intervalIntegral.integral_hasDerivAt_right
    (c.curvature_continuous.intervalIntegrable a s)
    c.curvature_continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
    c.curvature_continuous.continuousAt

theorem at_arg (he : ‖e‖=1) : Complex.exp ((e.arg:ℂ)*I)=e := by
  simpa only [he,Complex.ofReal_one,one_mul] using Complex.norm_mul_exp_arg_mul_I e

theorem heading_eq (a b : ℝ) : Complex.exp ((heading c a b:ℂ)*I)=c.tangent b := by
  let H (x : ℝ) := Complex.exp (-((heading c a x:ℂ)*I))*c.tangent x
  have hd (s : ℝ) : HasDerivAt H 0 s := by
    apply ((((heading_deriv c a s).ofReal_comp.mul_const I).neg.cexp).mul
      (c.tangent_deriv s)).congr_deriv
    ring
  have z := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=a) (b:=b) (fun s _ => hd s)
    (intervalIntegrable_const (c:=(0:ℂ)))
  rw [intervalIntegral.integral_zero,eq_comm,sub_eq_zero] at z
  have h : H a = 1 := by
    simp only [H,heading,intervalIntegral.integral_same,add_zero,Complex.exp_neg,
      at_arg (c.tangent_unit a)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mp (by rw [c.tangent_unit];norm_num))
  rw [←one_mul (c.tangent b),←show Complex.exp ((heading c a b:ℂ)*I)*
      Complex.exp (-((heading c a b:ℂ)*I))=1 by rw [←Complex.exp_add,add_neg_cancel,Complex.exp_zero],
    mul_assoc,show Complex.exp (-((heading c a b:ℂ)*I))*c.tangent b=1 from z.trans h,mul_one]
end Test

end

/-! ## Real-linear transport and an explicit complex solution -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Test
variable (c : ClosedFrenetCurve)


variable {δ : ℝ → ℝ}
def growth (r a : ℝ) (δ : ℝ → ℝ) (s : ℝ) :=
  (∫ y in a..s, cos (δ y))/(2*r)
def spin (r a : ℝ) (δ : ℝ → ℝ) (s : ℝ) := Complex.exp
  ((growth r a δ s:ℂ) + ((heading c a s - δ s : ℝ):ℂ)/2*I)

def transport (r s : ℝ) (z : ℂ) := c.tangent s*conj z/(2*r:ℂ)
def Carries (r : ℝ) (Z : ℝ → ℂ) : Prop :=
  ∀ s, HasDerivAt Z (transport c r s (Z s)) s

theorem growth_deriv (d : Develop c r δ) (a s : ℝ) :
    HasDerivAt (growth r a δ) (cos (δ s)/(2*r)) s := by
  apply HasDerivAt.div_const
  exact intervalIntegral.integral_hasDerivAt_right
    ((Real.continuous_cos.comp d.cont).intervalIntegrable a s)
    (Real.continuous_cos.comp d.cont).aestronglyMeasurable.stronglyMeasurableAtFilter (Real.continuous_cos.comp d.cont).continuousAt

theorem spin_relation (r a : ℝ) (δ : ℝ → ℝ) (s : ℝ) :
    c.tangent s*conj (spin c r a δ s) =
    spin c r a δ s*Complex.exp ((δ s:ℂ)*I) := by
  unfold spin
  rw [← heading_eq c a s,←Complex.exp_conj,←Complex.exp_add,←Complex.exp_add]
  congr 1
  simp only [map_add,map_sub,map_mul,map_div₀,map_ofNat,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_sub]
  ring

theorem spin_carries (p : 0<r) (d : Develop c r δ) (a : ℝ) : Carries c r (spin c r a δ) := by
  intro s
  apply ((growth_deriv c d a s).ofReal_comp.add
    ((((heading_deriv c a s).sub (d s)).ofReal_comp.div_const 2).mul_const I)).cexp.congr_deriv
  change spin c r a δ s * _ = _
  rw [transport,spin_relation,Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]
  push_cast
  have r0 : (r:ℂ) ≠ 0 := by exact_mod_cast p.ne'
  field_simp
  ring

theorem spin_norm (r a : ℝ) (δ : ℝ → ℝ) (s : ℝ) :
    ‖spin c r a δ s‖ = exp (growth r a δ s) := by
  rw [spin,Complex.norm_exp]
  simp [Complex.div_ofNat_im]

theorem spin_start (r a : ℝ) (δ : ℝ → ℝ) : ‖spin c r a δ a‖ = 1 := by
  simp [spin_norm,growth]

theorem spin_loss (p : 0<r) (d : Develop c r δ) (a : ℝ) :
    loss c r a δ=c.period/r-2*log ‖spin c r a δ (a+c.period)‖ := by
  have j : Continuous (fun s => cos (δ s)) := Real.continuous_cos.comp d.cont
  rw [spin_norm,log_exp,growth,loss,intervalIntegral.integral_sub intervalIntegrable_const
    (j.intervalIntegrable _ _),intervalIntegral.integral_const,smul_eq_mul]
  field_simp
  ring
end Test

end

/-! ## The fundamental map acts on the real plane -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Test
variable (c : ClosedFrenetCurve)


open scoped NNReal
theorem lift_unit (p : 0<r) (a : ℝ) (he : ‖e‖=1) :
    ∃ δ, Develop c r δ ∧ spin c r a δ a=e := by
  obtain ⟨δ,⟨d0,d⟩,_⟩ := solve c p a (heading c a a-2*e.arg)
  refine ⟨δ,d,?_⟩
  simp only [spin,d0,growth,intervalIntegral.integral_same,zero_div,Complex.ofReal_zero,zero_add]
  exact Eq.trans (congrArg Complex.exp (show _=(e.arg:ℂ)*I by push_cast;ring)) (at_arg he)

theorem transport_lip (p : 0<r) (s : ℝ) :
    LipschitzWith (⟨1/(2*r),by positivity⟩ : ℝ≥0) (transport c r s) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,dist_eq_norm,transport,transport,←sub_div,←mul_sub,←map_sub,norm_div,norm_mul,
    c.tangent_unit,one_mul,Complex.norm_conj,norm_mul,Complex.norm_ofNat,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos p]
  change _ ≤ 1/(2*r)*‖x-y‖
  rw [one_div,inv_mul_eq_div]

variable {c} {Z Y : ℝ → ℂ}
theorem Carries.unique (f : Carries c r Z) (g : Carries c r Y) (p : 0<r)
    (h : Z a=Y a) : Z=Y :=
  ODE_solution_unique_univ (v:=transport c r) (s:=fun _ => univ)
    (fun s => (transport_lip c p s).lipschitzOnWith)
    (fun s => ⟨f s,mem_univ _⟩) (fun s => ⟨g s,mem_univ _⟩) h

def BasisMap (Z Y : ℝ → ℂ) (s : ℝ) : ℂ →L[ℝ] ℂ :=
  Complex.reCLM.smulRight (Z s) + Complex.imCLM.smulRight (Y s)

def Fundamental (c : ClosedFrenetCurve) (r a : ℝ) (P : ℝ → ℂ →L[ℝ] ℂ) : Prop :=
  ∀ z, P a z=z ∧ Carries c r (fun s => P s z)

theorem assemble (f : Carries c r Z) (g : Carries c r Y)
    (z : Z a=1) (y : Y a=I) : Fundamental c r a (BasisMap Z Y) := by
  intro w
  constructor
  · change w.re • Z a+w.im • Y a=w
    rw [z,y,Complex.real_smul,Complex.real_smul,mul_one,Complex.re_add_im]
  intro s
  apply (((f s).const_smul w.re).add ((g s).const_smul w.im)).congr_deriv
  change w.re • transport c r s (Z s)+w.im • transport c r s (Y s) =
    transport c r s (w.re • Z s+w.im • Y s)
  simp only [Complex.real_smul,transport,map_add,map_mul,Complex.conj_ofReal]
  ring

theorem fundamental (c : ClosedFrenetCurve) (p : 0<r) (a : ℝ) :
    ∃ P, Fundamental c r a P := by
  obtain ⟨δ,d,h⟩ := lift_unit c p a (norm_one (α:=ℂ))
  obtain ⟨γ,g,y⟩ := lift_unit c p a Complex.norm_I
  exact ⟨_,assemble (spin_carries c p d a) (spin_carries c p g a) h y⟩
end Test

end

/-! ## The minimum development loss equals the one-period transfer expression -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Test
variable (c : ClosedFrenetCurve)


theorem attain (P : ℂ →L[ℝ] ℂ) : ∃ z : ℂ, ‖z‖=1 ∧ ‖P z‖=‖P‖ := by
  have h : (Metric.sphere (0:ℂ) 1).Nonempty := ⟨1,by simp⟩
  obtain ⟨z,hz,m⟩ := (isCompact_sphere (0:ℂ) 1).exists_isMaxOn h P.continuous.norm.continuousOn
  have n : ‖z‖=1 := by simpa using hz
  refine ⟨z,n,le_antisymm (by simpa only [n,mul_one] using P.le_opNorm z) ?_⟩
  exact ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg _) (fun x hx =>
    m (show x∈Metric.sphere (0:ℂ) 1 by simpa using hx))

variable {c} {P : ℝ → ℂ →L[ℝ] ℂ} {δ : ℝ → ℝ}
theorem Fundamental.at_end (f : Fundamental c r a P) (p : 0<r) (d : Develop c r δ) (b : ℝ) :
    spin c r a δ b=P b (spin c r a δ a) :=
  congrFun ((spin_carries c p d a).unique (f _).2 p (f _).1.symm) b

theorem Fundamental.minimum (f : Fundamental c r a P) (p : 0<r) :
    IsLeast {x | ∃ δ, Develop c r δ ∧ loss c r a δ=x}
      (c.period/r-2*log ‖P (a+c.period)‖) := by
  constructor
  · obtain ⟨z,h,n⟩ := attain (P (a+c.period))
    obtain ⟨δ,d,j⟩ := lift_unit c p a h
    exact ⟨δ,d,by rw [spin_loss c p d,f.at_end p d,j,n]⟩
  rintro x ⟨δ,d,rfl⟩
  rw [spin_loss c p d]
  have h : 0 < ‖spin c r a δ (a+c.period)‖ := by rw [spin_norm];positivity
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply log_le_log h
  rw [f.at_end p d]
  simpa only [spin_start,mul_one] using (P (a+c.period)).le_opNorm (spin c r a δ a)
end Test

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Test.heading_eq
#print axioms LengthGrowth.LongChords.Test.spin_carries
#print axioms LengthGrowth.LongChords.Test.spin_loss
#print axioms LengthGrowth.LongChords.Test.fundamental
#print axioms LengthGrowth.LongChords.Test.Fundamental.minimum
