import LengthGrowth.Winding.Reflections
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Winding
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

open Complex MeasureTheory
variable {L C ε : ℝ} {K k : ℝ → ℝ} {X T P : ℝ → ℂ}

/-- Exponential control, in both the coordinate and the arc integral. -/
theorem integral_tail {f : ℝ → ℝ} (hf : Continuous f)
    (hb : ∀ s, 0 ≤ s → |f s| ≤ C*Winding.tail s) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn f (Ioi t) ∧ |∫ s in Ioi t, f s| ≤ 8*C*tail t := by
  have hn : (-(1/8):ℝ) < 0 := by norm_num
  have hi := (integrableOn_exp_mul_Ioi hn t).const_mul C
  have hd : ∀ᵐ x ∂volume.restrict (Ioi t), ‖f x‖ ≤ C*Real.exp (-(1/8)*x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs]
    exact hb x (ht.trans (le_of_lt hx))
  have hg : IntegrableOn f (Ioi t) := Integrable.mono' hi hf.aestronglyMeasurable hd
  refine ⟨hg,?_⟩
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  apply (integral_mono_ae hg.norm hi hd).trans
  rw [integral_const_mul,integral_exp_mul_Ioi hn]
  unfold tail
  exact le_of_eq (by ring)

/-- Phase normalized to agree with arclength at the infinite end. -/
def theta (K : ℝ → ℝ) (s : ℝ) :=
  (∫ u in (0:ℝ)..s, K u) - ∫ u in Ioi (0:ℝ), K u - 1

theorem theta_d (hc : Continuous K) (s : ℝ) : HasDerivAt (theta K) (K s) s :=
  (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).sub_const _

theorem RoundEnd.theta_gap (r : RoundEnd K P C) (hc : Continuous K)
    {s : ℝ} (hs : 0 ≤ s) : |theta K s - s| ≤ 8*C*Winding.tail s := by
  have h : Continuous (fun x => K x - 1) := hc.sub continuous_const
  have i := intervalIntegral.integral_Ioi_sub_Ioi (integral_tail h r.curve le_rfl).1 hs
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable 0 s) intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_one] at i
  have e : theta K s - s = -(∫ u in Ioi s, K u - 1) := by
    unfold theta
    linarith only [i]
  rw [e,abs_neg]
  exact (integral_tail h r.curve hs).2

def profile (K : ℝ → ℝ) (P : ℝ → ℂ) (q s : ℝ) := spin (q + theta K s)*P s

theorem RoundEnd.profile_cont (r : RoundEnd K P C) (hc : Continuous K) (q : ℝ) :
    Continuous (profile K P q) := by
  have d := continuous_iff_continuousAt.mpr fun x => (theta_d hc x).continuousAt
  have p := continuous_iff_continuousAt.mpr fun x => (r.law x).continuousAt
  exact (spin_cont.comp (continuous_const.add d)).mul p

theorem profile_norm (K : ℝ → ℝ) (P : ℝ → ℂ) (q s : ℝ) :
    ‖profile K P q s‖ = ‖P s‖ := by rw [profile,norm_mul,spin_norm,one_mul]

theorem RoundEnd.profile_gap (r : RoundEnd K P C) (hc : Continuous K)
    (q : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    ‖profile K P q s - circle (q+s)‖ ≤ 9*C*Winding.tail s := by
  have h : ‖spin (q+theta K s) - spin (q+s)‖ ≤ 8*C*Winding.tail s := by
    apply (spin_lip _ _).trans
    rw [add_sub_add_left_eq_sub]
    exact r.theta_gap hc hs
  rw [show profile K P q s - circle (q+s) =
    spin (q+theta K s)*(P s+I) - (spin (q+theta K s)-spin (q+s))*I by
      unfold profile circle; ring]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,spin_norm,one_mul,norm_mul,norm_I,mul_one]
  exact (add_le_add (r.tail _ hs) h).trans (le_of_eq (by unfold Winding.tail; ring))

end LengthGrowth.Winding
#print axioms LengthGrowth.Winding.integral_tail
#print axioms LengthGrowth.Winding.RoundEnd.theta_gap
#print axioms LengthGrowth.Winding.RoundEnd.profile_gap
