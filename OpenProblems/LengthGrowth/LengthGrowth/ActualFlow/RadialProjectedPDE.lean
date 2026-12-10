import LengthGrowth.ActualFlow.RadialCoefficientCalculus
import LengthGrowth.ActualFlow.RadialGroupedProduct
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Shift

noncomputable section
open Set
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false
namespace LengthGrowth.RadialWiener.Coefficients

theorem coeff_real_smul (v : ℝ) (f : ℝ → ℂ) (n : ℤ) :
    coeff (fun x => v • f x) n = v • coeff f n := by
  simp only [coeff_integral,Complex.real_smul]
  have eq (x) : character n x*((v:ℂ)*f x) = (v:ℂ)*(character n x*f x) := by ring
  simp_rw [eq]
  rw [intervalIntegral.integral_const_mul]
  ring

theorem derivative_periodic {f : ℝ → ℂ} (per : Function.Periodic f period) :
    Function.Periodic (deriv f) period := by
  intro y
  rw [←deriv_comp_add_const (f:=f)]
  exact congrArg (fun g : ℝ → ℂ => deriv g y) (funext per)

theorem iterated_periodic {f : ℝ → ℂ} (per : Function.Periodic f period) (k : ℕ) :
    Function.Periodic (iteratedDeriv k f) period := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using per
  | succ k h => rw [iteratedDeriv_succ]; exact derivative_periodic h

theorem coeff_derivative_order {f : ℝ → ℂ} (per : Function.Periodic f period)
    (smooth : ContDiff ℝ ∞ f) (n : ℤ) (k : ℕ) :
    coeff (iteratedDeriv k f) n = (Complex.I*(n:ℂ))^k * coeff f n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have edge : iteratedDeriv k f period = iteratedDeriv k f 0 := by
      simpa only [zero_add] using iterated_periodic per k 0
    have d (s) : HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k+1) f s) s := by
      rw [iteratedDeriv_succ]
      exact ((contDiff_infty.mp smooth (k+1)).differentiable_iteratedDeriv k (by exact_mod_cast Nat.lt_succ_self k) s).hasDerivAt
    rw [coeff_space n edge d ((contDiff_infty.mp smooth (k+1)).continuous_iteratedDeriv _ le_rfl),ih,pow_succ]
    ring

def radialTimeRhs (m : ℝ) (N H : ℝ → ℂ) (x : ℝ) :=
  N x - (1/m)^4 • iteratedDeriv 4 H x - ((5/2 : ℝ)*(1/m)^2) • iteratedDeriv 2 H x - (2:ℝ) • H x

theorem coeff_radialTimeRhs (m : ℝ) {N H : ℝ → ℂ} (cn : Continuous N)
    (per : Function.Periodic H period) (smooth : ContDiff ℝ ∞ H) (n : ℤ) :
    coeff (radialTimeRhs m N H) n = coeff N n - symbol (coverFreq m n) • coeff H n := by
  have c4 := ((contDiff_infty.mp smooth 4).continuous_iteratedDeriv 4 le_rfl).const_smul ((1/m)^4)
  have c2 := ((contDiff_infty.mp smooth 2).continuous_iteratedDeriv 2 le_rfl).const_smul ((5/2:ℝ)*(1/m)^2)
  have c0 := smooth.continuous.const_smul (2:ℝ)
  unfold radialTimeRhs
  have cut0 := coeff_sub ((cn.sub c4).sub c2) c0 n
  have cut2 : coeff (N-(1/m)^4 • iteratedDeriv 4 H-((5/2:ℝ)*(1/m)^2) • iteratedDeriv 2 H) n =
    coeff (N-(1/m)^4 • iteratedDeriv 4 H) n - coeff (((5/2:ℝ)*(1/m)^2) • iteratedDeriv 2 H) n :=
      coeff_sub (cn.sub c4) c2 n
  have cut4 : coeff (N-(1/m)^4 • iteratedDeriv 4 H) n =
    coeff N n - coeff ((1/m)^4 • iteratedDeriv 4 H) n := coeff_sub cn c4 n
  simp only [Pi.sub_apply,Pi.smul_apply] at cut0
  have sm (v : ℝ) (f : ℝ → ℂ) : coeff (v • f) n = v • coeff f n := coeff_real_smul v f n
  rw [cut0,cut2,cut4,
    sm,sm,sm,coeff_derivative_order per smooth,
    coeff_derivative_order per smooth]
  have i2 : (Complex.I*(n:ℂ))^2 = -(n:ℂ)^2 := by rw [mul_pow,Complex.I_sq];ring
  have i4 : (Complex.I*(n:ℂ))^4 = (n:ℂ)^4 := by
    calc
      _ = ((Complex.I*(n:ℂ))^2)^2 := by ring
      _ = _ := by rw [i2];ring
  rw [i2,i4]
  simp only [symbol,coverFreq,Complex.real_smul]
  push_cast
  ring

/-- On the fixed period 2π angle x=y/m of an m-cover, the pointwise radial
equation yields every actual normalized Fourier coefficient equation. -/
theorem project_radial_pde (m : ℝ) {H N : ℝ → ℝ → ℂ} {I : Set ℝ} (hI : IsOpen I)
    (ch : ContinuousOn (fun z : ℝ×ℝ => H z.1 z.2) (I ×ˢ Icc 0 period))
    (ct : ContinuousOn (fun z : ℝ×ℝ => radialTimeRhs m (N z.1) (H z.1) z.2) (I ×ˢ Icc 0 period))
    (cn : ∀ t ∈ I, Continuous (N t)) (per : ∀ t ∈ I, Function.Periodic (H t) period)
    (smooth : ∀ t ∈ I, ContDiff ℝ ∞ (H t))
    (pde : ∀ t ∈ I, ∀ x ∈ Icc 0 period, HasDerivAt (fun s => H s x) (radialTimeRhs m (N t) (H t) x) t)
    {t : ℝ} (ht : t ∈ I) (n : ℤ) :
    HasDerivAt (fun s => coeff (H s) n) (coeff (N t) n - symbol (coverFreq m n) • coeff (H t) n) t :=
  (coeff_time hI ch ct pde n ht).congr_deriv (coeff_radialTimeRhs m (cn t ht) (per t ht) (smooth t ht) n)

end LengthGrowth.RadialWiener.Coefficients
#print axioms LengthGrowth.RadialWiener.Coefficients.project_radial_pde
