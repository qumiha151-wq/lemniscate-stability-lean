import TurnCenterFlow.ManyTurnDisk
import Mathlib.Analysis.Fourier.AddCircle

/-! # Fourier modes and signed angle of a one-turn slice -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace MigrationGeometry.Flow.TurnCenter
namespace Actual

section
open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open Complex (I)
variable {c : ForwardImmersion} {n s a b x y k r : ℝ}
namespace Slice
variable (p : Slice) {e : ℂ}


def coeff (w : ℝ → ℝ) (j : ℤ) :=
  fourierCoeffOn p.lp (fun s => (w s : ℂ)) j
def power (w : ℝ → ℝ) (j : ℤ) := ‖p.coeff w j‖^2

theorem spectrum {w : ℝ → ℝ} (cw : Continuous w) :
    HasSum (p.power w) (p.avg (fun s => w s^2)) := by
  have h : Continuous (fun s => (w s : ℂ)) := by fun_prop
  have m : MemLp (fun s => (w s : ℂ)) 2 (volume.restrict (Ioc 0 p.L)) :=
    (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mpr
      ((h.norm.pow 2).intervalIntegrable 0 p.L).1
  simpa only [power,coeff,avg,sub_zero,smul_eq_mul,Complex.norm_real,Real.norm_eq_abs,
    sq_abs,div_eq_inv_mul] using! hasSum_sq_fourierCoeffOn p.lp m

theorem derivative_power {w z : ℝ → ℝ} (e : |p.n|=1) (per : Function.Periodic w p.L)
    (d : ∀ s, HasDerivAt w (p.rate*z s) s) (cz : Continuous z) {j : ℤ} (nz : j≠0) :
    p.power z j = (j:ℝ)^2*p.power w j := by
  let f (s) := (w s:ℂ)
  let g (s) := (p.rate:ℂ)*(z s:ℂ)
  have df (s) : HasDerivAt f (g s) s := by
    unfold g; rw [← Complex.ofReal_mul]
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (d s)
  have cg : Continuous g := by unfold g;fun_prop
  have m := fourierCoeffOn_of_hasDerivAt p.lp nz (fun x _ => df x) (cg.intervalIntegrable _ _)
  have eq : f p.L=f 0 := by unfold f;rw [show w p.L=w 0 by simpa using per 0]
  rw [eq,sub_self,mul_zero,zero_sub] at m
  have u : fourierCoeffOn p.lp g j=(p.rate:ℂ)*p.coeff z j := by
    rw [coeff,fourierCoeffOn_eq_integral,fourierCoeffOn_eq_integral]
    simp only [smul_eq_mul,Complex.real_smul,g]
    rw [←mul_assoc, mul_comm (p.rate:ℂ),mul_assoc]
    congr 1
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    ring
  rw [u] at m
  have i := congrArg norm m
  simp only [norm_mul,norm_div,norm_one,norm_neg,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_I,mul_one,Complex.norm_intCast,abs_of_pos p.lp,abs_of_pos Real.pi_pos,
    Complex.ofReal_zero,sub_zero,Complex.norm_ofNat] at i
  have nz' : (j:ℝ) ≠ 0 := by exact_mod_cast nz
  have b : ‖p.coeff w j‖ * (2*π* |(j:ℝ)|) = p.L*(|p.rate| *‖p.coeff z j‖) := by
    change ‖fourierCoeffOn p.lp f j‖ * _ = _
    rw [i]
    field_simp [pi_ne_zero,abs_ne_zero.mpr nz']
  have y : ‖p.coeff z j‖ = |(j:ℝ)| *‖p.coeff w j‖ := by
    rw [←mul_assoc p.L,mul_comm p.L,p.abs_wL,e,mul_one] at b
    apply mul_left_cancel₀ (show (2:ℝ)*π≠0 by positivity)
    linarith only [b]
  rw [power,power,y,mul_pow,sq_abs]

end Slice

end

/-! ## Separating the two first harmonics in Parseval -/

section
open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open Complex (I)
variable {c : ForwardImmersion} {n s a b x y k r : ℝ}
namespace Slice
variable (p : Slice) {e : ℂ}


theorem spectral_gap {w z : ℝ → ℝ} (e : |p.n|=1) (per : Function.Periodic w p.L)
    (d : ∀ s, HasDerivAt w (p.rate*z s) s) (cz : Continuous z)
    (a : p.avg w = 0) {M : ℝ} (b : ∀ j : ℤ, |j|=1 → p.power w j ≤ M) :
    p.avg (fun s => w s^2) ≤ p.avg (fun s => z s^2) ∧
    4*p.avg (fun s => w s^2) ≤ p.avg (fun s => z s^2) + 6*M := by
  have cw := continuous_iff_continuousAt.mpr (fun s => (d s).continuousAt)
  have v : p.power w 0=0 := by
    have i : (∫ s in 0..p.L, w s) = 0 := by rw [p.mass,a,mul_zero]
    rw [power,coeff,fourierCoeffOn_eq_integral]
    rw [intervalIntegral.integral_of_le p.lp.le] at i
    simp [intervalIntegral.integral_of_le p.lp.le,integral_complex_ofReal,i]
  have a₁ (j) : p.power w j ≤ p.power z j := by
    by_cases h : j=0
    · rw [h,v,power];positivity
    have r : (1:ℝ) ≤ |(j:ℝ)| := by exact_mod_cast Int.one_le_abs h
    rw [p.derivative_power e per d cz h,←sq_abs]
    exact le_mul_of_one_le_left (by unfold power;positivity) (one_le_pow₀ r)
  refine ⟨hasSum_le a₁ (p.spectrum cw) (p.spectrum cz),?_⟩
  have s₁ : HasSum (fun j : ℤ => if j=1 then 3*M else 0) (3*M) := hasSum_ite_eq 1 (3*M)
  have s₂ : HasSum (fun j : ℤ => if j= -1 then 3*M else 0) (3*M) := hasSum_ite_eq (-1) (3*M)
  rw [show (6:ℝ)*M=3*M+3*M by ring]
  refine hasSum_le (fun j => ?_) ((p.spectrum cw).mul_left 4)
    ((p.spectrum cz).add (s₁.add s₂))
  by_cases i : j=1
  · subst j
    norm_num
    linarith only [b 1 (by norm_num),a₁ 1]
  by_cases k : j= -1
  · subst j
    norm_num
    linarith only [b (-1) (by norm_num),a₁ (-1)]
  simp only [if_neg i,if_neg k,add_zero]
  by_cases h : j=0
  · rw [h,v, mul_zero,power];positivity
  have r : (2:ℝ) ≤ |(j:ℝ)| := by exact_mod_cast (show (2:ℤ) ≤ |j| by
    rcases le_total j 0 with l|l
    · rw [abs_of_nonpos l];omega
    · rw [abs_of_nonneg l];omega)
  rw [p.derivative_power e per d cz h,←sq_abs]
  exact mul_le_mul_of_nonneg_right (by nlinarith only [r]) (by unfold power;positivity)

end Slice

end

/-! ## A periodic primitive of the signed curvature deviation -/

section
open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open Complex (I)
variable {c : ForwardImmersion} {n s a b x y k r : ℝ}
namespace Slice
variable (p : Slice) {e : ℂ}


def lift (s : ℝ) := ∫ y in 0..s, p.rate*p.u y
def angle (s : ℝ) := p.lift s - p.avg p.lift
def m := √(p.avg (fun s => p.angle s^2))

theorem dlift (s : ℝ) : HasDerivAt p.lift (p.rate*p.u s) s := by
  have c : Continuous (fun s => p.rate*p.u s) := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 s)
    c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt

theorem dAngle (s : ℝ) : HasDerivAt p.angle (p.rate*p.u s) s :=
  (p.dlift s).sub_const _

@[fun_prop] theorem angle_cont : Continuous p.angle :=
  continuous_iff_continuousAt.mpr (fun x => (p.dAngle x).continuousAt)

theorem angle_per : Function.Periodic p.angle p.L := by
  have d : Function.Periodic (fun s => p.rate*p.u s) p.L := by
    intro s;simp only [p.u_per s]
  have c : Continuous (fun s => p.rate*p.u s) := by fun_prop
  intro s
  simp only [angle,lift]
  rw [←intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable 0 s)
    (c.intervalIntegrable s (s+p.L)),d.intervalIntegral_add_eq s 0,zero_add,p.mass,p.avg_mul,
    p.u_avg,mul_zero,mul_zero,add_zero]

theorem angle_avg : p.avg p.angle = 0 := by
  have c := continuous_iff_continuousAt.mpr (fun x => (p.dlift x).continuousAt)
  rw [show p.angle=(fun x => p.lift x-p.avg p.lift) from rfl,p.avg_sub c continuous_const,
    p.avg_c,sub_self]

theorem m0 : 0 ≤ p.m := Real.sqrt_nonneg _
theorem m2 : p.avg (fun s => p.angle s^2)=p.m^2 :=
  (Real.sq_sqrt (p.nn (fun s => sq_nonneg (p.angle s)))).symm

def base (s : ℝ) := p.c.tangent s * Complex.exp (-(p.angle s:ℂ)*I)

theorem base_norm (s : ℝ) : ‖p.base s‖=1 := by
  rw [base,norm_mul,p.c.tangent_unit,one_mul,←Complex.ofReal_neg,Complex.norm_exp_ofReal_mul_I]

theorem base_per : Function.Periodic p.base p.L := by
  intro s
  simp only [base,p.angle_per s,L,p.c.tangent_periodic s]

theorem dBase (s : ℝ) :
    HasDerivAt p.base ((p.rate:ℂ)*I*p.base s) s := by
  have x : HasDerivAt (fun t => (p.angle t:ℂ)) (↑(p.rate*p.u s)) s :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (p.dAngle s)
  apply ((p.c.tangent_deriv s).mul ((x.neg.mul_const I).cexp)).congr_deriv
  rw [p.ku]
  simp only [Pi.neg_apply,base,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_one]
  ring

@[fun_prop] theorem base_cont : Continuous p.base :=
  continuous_iff_continuousAt.mpr (fun s => (p.dBase s).continuousAt)

theorem frame_eq (s : ℝ) : p.c.tangent s = p.base s*Complex.exp ((p.angle s:ℂ)*I) := by
  rw [base,mul_assoc,←Complex.exp_add,neg_mul,neg_add_cancel,Complex.exp_zero,mul_one]

theorem solve (s : ℝ) : p.base s = p.base 0 * Complex.exp ((p.rate:ℂ)*I*s) := by
  let F (s : ℝ) := p.base s*Complex.exp (-((p.rate:ℂ)*I)*(s:ℂ))
  have i (s) : HasDerivAt F 0 s := by
    apply ((p.dBase s).mul ((Complex.ofRealCLM.hasDerivAt.const_mul (-((p.rate:ℂ)*I))).cexp)).congr_deriv
    simp only [Complex.ofRealCLM_apply,Complex.ofReal_one]
    ring
  have z := is_const_of_deriv_eq_zero (fun s => (i s).differentiableAt) (fun s => (i s).deriv) s 0
  simp only [F,Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one] at z
  rw [←z,mul_assoc,←Complex.exp_add,neg_mul,neg_add_cancel,Complex.exp_zero,mul_one]

end Slice

end

end Actual

end MigrationGeometry.Flow.TurnCenter

#print axioms MigrationGeometry.Flow.TurnCenter.Actual.Slice.derivative_power
#print axioms MigrationGeometry.Flow.TurnCenter.Actual.Slice.spectral_gap
#print axioms MigrationGeometry.Flow.TurnCenter.Actual.Slice.dBase
#print axioms MigrationGeometry.Flow.TurnCenter.Actual.Slice.solve
