import LengthGrowth.ActualFlow.EndReduced

/-! Reading the two smooth initial corrections as a single real spatial jet.
The support travels with the right endpoint and has length at most R,
so its spatial L² norm gains the inverse square root of R. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
open Corrector

set_option maxHeartbeats 750000

def modeJet (R ω C : ℝ) (w v : ℝ → ℝ) (z : Targets) (i : ℕ) (t x : ℝ) :=
  z.1 * fastSpace w R ω i t x + (z.2-C*z.1)*spaceTerm v R ω i t x

theorem mode_sub (R ω C : ℝ) (w v : ℝ → ℝ) (z y : Targets) (i : ℕ) (t : ℝ) :
    modeJet R ω C w v (z-y) i t = modeJet R ω C w v z i t - modeJet R ω C w v y i t := by
  funext x
  simp only [Pi.sub_apply,modeJet,Prod.fst_sub,Prod.snd_sub]
  ring

namespace Modes

variable {R M N ω η : ℝ} {w v : ℝ → ℝ} (m : Modes R M N ω η w v)
include m

theorem mode_cont (C : ℝ) (z : Targets) (i : ℕ) (hi : i ≤ 4) :
    Continuous (Function.uncurry (modeJet R ω C w v z i)) :=
  (continuous_const.mul (fast_space_cont R ω m.mass.smooth i hi)).add
    (continuous_const.mul (space_cont R ω m.normalized.smooth i hi))

theorem mode_deriv (C : ℝ) (z : Targets) (i : ℕ) (hi : i < 4) (t x : ℝ) :
    HasDerivAt (modeJet R ω C w v z i t) (modeJet R ω C w v z (i+1) t x) x := by
  have hf : ContDiff ℝ 4 (Corrector.fast w R ω t) :=
    contDiff_const.mul (m.mass.smooth.comp (contDiff_const.sub contDiff_id))
  have hs : ContDiff ℝ 4 (transported v R ω t) :=
    contDiff_const.mul (m.normalized.smooth.comp (contDiff_const.sub contDiff_id))
  have a := (hf.differentiable_iteratedDeriv i (by exact_mod_cast hi) x).hasDerivAt
  have b := (hs.differentiable_iteratedDeriv i (by exact_mod_cast hi) x).hasDerivAt
  simp only [modeJet,fastSpace,spaceTerm,iteratedDeriv_succ]
  exact (a.const_mul z.1).add (b.const_mul (z.2-C*z.1))

theorem mode_right (C : ℝ) (z : Targets) (hr : 1 ≤ R) (hw : 0 ≤ ω)
    {t : ℝ} (ht : 0 ≤ t) :
    modeJet R ω C w v z 1 t (lengthAt R ω t) = 0 := by
  rw [lengthAt,max_eq_left ht,modeJet,fastSpace,spaceTerm,
    m.fast.endpoints t ht _ (.inr le_rfl) 1,
    quiet hr m.normalized.outside hw t ht _ (.inr le_rfl) 1]
  ring

theorem mode_left (C : ℝ) (z : Targets) (hr : 1 ≤ R) (i : ℕ)
    {t x : ℝ} (hx : x ≤ ω*t) :
    modeJet R ω C w v z i t x = 0 := by
  have he : R/2 < R+ω*t-x := by linarith
  rw [modeJet,fastSpace,spaceTerm,fast_jet,transported_jet,
    (m.mass.outside _ (.inr he)).iteratedDeriv_eq i,
    (m.normalized.outside _ (.inr he)).iteratedDeriv_eq i]
  simp

theorem mode_point (hr : 1 ≤ R) (hη : η ≤ 1/8) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (C : ℝ) (z : Targets) {t : ℝ} (ht : 0 ≤ t) (i : ℕ) (hi : i ≤ 4) (x : ℝ) :
    |modeJet R ω C w v z i t x| ≤ (M+(1+|C|)*N) * (‖z‖ / R) * Real.exp (-η*t) := by
  have ha : |z.1| ≤ ‖z‖ := by rw [← Real.norm_eq_abs]; exact norm_fst_le z
  have hb : |z.2| ≤ ‖z‖ := by rw [← Real.norm_eq_abs]; exact norm_snd_le z
  have hc : |z.2-C*z.1| ≤ (1+|C|)*‖z‖ := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,add_mul,one_mul]
    exact add_le_add hb (mul_le_mul_of_nonneg_left ha (abs_nonneg _))
  have he : -t/2 ≤ -η*t := by linarith [mul_le_mul_of_nonneg_right hη ht]
  have hf : |fastSpace w R ω i t x| ≤ Real.exp (-η*t)*(M*R⁻¹) := by
    rw [fastSpace,fast_jet,abs_mul,abs_of_pos (Real.exp_pos _),abs_mul,abs_pow,abs_neg,
      abs_one,one_pow,one_mul]
    exact (mul_le_mul_of_nonneg_left (m.mass.size _ i hi) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith))
        (mul_nonneg hM (by positivity)))
  have hs : |spaceTerm v R ω i t x| ≤ Real.exp (-η*t)*(N*R⁻¹) :=
    (space_bound R ω m.normalized.size i hi t x).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) (by positivity))
  rw [modeJet]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul ha hf (abs_nonneg _) (norm_nonneg _))
    (mul_le_mul hc hs (abs_nonneg _) (by positivity))).trans_eq (by rw [div_eq_mul_inv]; ring)

omit m in
private theorem shift_bound {f : ℝ → ℝ} {a A : ℝ} (hr : 1 ≤ R) (ha : 0 ≤ a)
    (hc : Continuous f) (hz : ∀ x, x ≤ a → f x = 0) (hf : ∀ x, |f x| ≤ A) :
    endNorm (R+a) f ≤ A * Real.sqrt R := by
  have hi (p q : ℝ) : IntervalIntegrable (fun x => (f x)^2) volume p q :=
    (hc.pow 2).intervalIntegrable p q
  have he : (∫ x in (0:ℝ)..a, (f x)^2) = 0 := by
    conv_rhs => rw [← intervalIntegral.integral_zero (a := 0) (b := a) (μ := volume)]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le ha] at hx
    simp [hz x hx.2]
  rw [endNorm,← intervalIntegral.integral_of_le (by linarith : 0 ≤ R+a),
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 a) (hi a (R+a)),he,zero_add]
  have hb : (∫ x in a..(R+a), (f x)^2) ≤ A^2 * R := by
    refine (intervalIntegral.integral_mono_on (by linarith : a ≤ R+a) (hi a (R+a))
      (intervalIntegrable_const (c := A^2)) ?_).trans_eq ?_
    · intro x _
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hf x) 2
    · rw [intervalIntegral.integral_const,add_sub_cancel_right,smul_eq_mul,mul_comm]
  exact (Real.sqrt_le_sqrt hb).trans_eq
    (by rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ((abs_nonneg _).trans (hf 0))])

theorem mode_bound (hr : 1 ≤ R) (hw : 0 ≤ ω) (hη : η ≤ 1/8) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (C : ℝ) (z : Targets) {t : ℝ} (ht : 0 ≤ t) (i : ℕ) (hi : i ≤ 4) :
    endNorm (lengthAt R ω t) (modeJet R ω C w v z i t) ≤
      (M+(1+|C|)*N) * (‖z‖ / Real.sqrt R) * Real.exp (-η*t) := by
  rw [lengthAt,max_eq_left ht]
  refine (shift_bound hr (mul_nonneg hw ht)
    ((m.mode_cont C z i hi).uncurry_left t) (fun _ hx => m.mode_left C z hr i hx)
    (m.mode_point hr hη hM hN C z ht i hi)).trans_eq ?_
  have hp : 0 < R := zero_lt_one.trans_le hr
  have hq := Real.sqrt_pos.mpr hp
  field_simp
  ring_nf
  rw [Real.sq_sqrt hp.le]

end Modes

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.mode_sub
#print axioms LengthGrowth.RotatingFront.Rows.Join.Modes.mode_cont
#print axioms LengthGrowth.RotatingFront.Rows.Join.Modes.mode_deriv
#print axioms LengthGrowth.RotatingFront.Rows.Join.Modes.mode_right
#print axioms LengthGrowth.RotatingFront.Rows.Join.Modes.mode_point
#print axioms LengthGrowth.RotatingFront.Rows.Join.Modes.mode_bound
