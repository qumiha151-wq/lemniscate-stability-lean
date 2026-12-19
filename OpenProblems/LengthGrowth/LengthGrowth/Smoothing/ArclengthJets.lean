import LengthGrowth.ActualFlow.ForceMaterialEquation
import LengthGrowth.ActualFlow.NashSharp

/-! # Curvature derivatives on the unit arclength interval -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff
open LengthGrowth LengthGrowth.ActualFlow
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace LengthGrowth.Smoothing


/-- Iterated arclength derivatives, in the original material labels. -/
def jet (X : ℝ → ℂ) : ℕ → ℝ → ℝ
  | 0 => curvature X
  | i+1 => arcDerivative X (jet X i)

/-- Pull a scalar of inverse-length degree d to the unit interval. -/
def pull (g : PeriodicRegularPosition) (d : ℕ) (f : ℝ → ℝ) (x : ℝ) :=
  g.length^d*f (g.arclengthInverse (g.length*x))

def K (g : PeriodicRegularPosition) (i : ℕ) := pull g (i+1) (jet g.position i)

def A (g : PeriodicRegularPosition) (i : ℕ) := ∫ x in (0:ℝ)..1,K g i x^2

variable (g : PeriodicRegularPosition) (i : ℕ)

theorem jet_s : ContDiff ℝ ∞ (jet g.position i) := by
  induction i with
  | zero => exact curvature_smooth g.smooth g.regular
  | succ n ih => exact arcDerivative_smooth g.smooth g.regular ih

theorem jet_p : Function.Periodic (jet g.position i) g.period := by
  induction i with
  | zero => exact curvature_periodic g.smooth g.regular g.periodic
  | succ n ih =>
    exact arcDerivative_periodic g.smooth g.periodic ((jet_s g n).differentiable (by simp)) ih

theorem pull_c {f : ℝ → ℝ} (cf : Continuous f) :
    Continuous (pull g i f) :=
  (cf.comp (g.inverse_continuous.comp (continuous_id'.const_mul _))).const_mul _

theorem pull_d {f : ℝ → ℝ} (hf : Differentiable ℝ f) (x : ℝ) :
    HasDerivAt (pull g i f) (pull g (i+1) (arcDerivative g.position f) x) x := by
  apply (((hf _).hasDerivAt.comp x ((g.inverse_hasDerivAt (g.length*x)).comp x
    ((hasDerivAt_id' x).const_mul g.length))).const_mul (g.length^i)).congr_deriv
  rw [pull,arcDerivative,smul_eq_mul,pow_succ]
  simp only [Function.comp_apply]
  ring

theorem pull_int {f : ℝ → ℝ} (cf : Continuous f) :
    (∫ x in (0:ℝ)..1,pull g (i+1) f x)=
    g.length^i*(∫ u in (0:ℝ)..g.period,f u*speed g.position u) := by
  have z := intervalIntegral.integral_comp_mul_left (a:=(0:ℝ)) (b:=1)
    (fun s => f (g.arclengthInverse s)) g.length_pos.ne'
  rw [mul_zero,mul_one,g.integral_comp_inverse cf,smul_eq_mul] at z
  unfold pull
  rw [intervalIntegral.integral_const_mul,z,pow_succ,mul_assoc,mul_inv_cancel_left₀ g.length_pos.ne']

theorem K_c : Continuous (K g i) := pull_c g _ (jet_s g i).continuous

theorem K_d (x : ℝ) : HasDerivAt (K g i) (K g (i+1) x) x :=
  pull_d g _ ((jet_s g i).differentiable (by simp)) x

theorem K_ends : K g i 1=K g i 0 := by
  have b : g.arclengthInverse g.length=g.period := by
    have h := g.arclength_inverse_right g.period
    rwa [g.arclength_length] at h
  have z := jet_p g i 0
  rw [zero_add] at z
  rw [K,pull,pull,mul_zero,mul_one,g.inverse_zero,b,z]

theorem A_nonneg : 0 ≤ A g i :=
  intervalIntegral.integral_nonneg_of_forall zero_le_one (fun _ => sq_nonneg _)

theorem A_eq : A g i=g.length^(2*i+1)*
    (∫ u in (0:ℝ)..g.period,jet g.position i u^2*speed g.position u) := by
  have e (x : ℝ) : K g i x^2=pull g (2*i+1+1) (fun u => jet g.position i u^2) x := by
    rw [K,pull,pull,mul_pow,←pow_mul,show (i+1)*2=2*i+1+1 by omega]
  unfold A
  simp_rw [e]
  exact pull_int g _ ((jet_s g i).continuous.pow 2)

end LengthGrowth.Smoothing

#print axioms LengthGrowth.Smoothing.K_d
#print axioms LengthGrowth.Smoothing.A_eq
