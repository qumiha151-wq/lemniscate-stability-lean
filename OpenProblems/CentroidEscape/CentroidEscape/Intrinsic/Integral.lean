import CentroidEscape.Intrinsic.Parseval
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Integrating the cost over a single full interval. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace CentroidEscape.Intrinsic
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open Real
set_option exponentiation.threshold 8192

theorem draw_continuous (xs : List ℤ) : Continuous (draw xs) :=
  continuous_iff_continuousAt.mpr fun t => (draw_deriv xs t).continuousAt

def strength (y : Lines) (t : ℝ) :=
  (2-3/4*(draw y.k t)^2)^2 + (draw y.f t)^2 + (draw y.g t)^2

def stressNum (y : Lines) := 8*Q^2 - 3*(val y.k)^2

def MeanSmall (y : Lines) : Prop :=
    digit high (2*width) (stressNum y) +
      16*grid^2*(digit high width (val y.f) + digit high width (val y.g))
    ≤ 7*(16*grid^4)
instance (y : Lines) : Decidable (MeanSmall y) := by unfold MeanSmall; infer_instance

theorem strength_nonneg (y : Lines) (t : ℝ) : 0 ≤ strength y t := by
  unfold strength
  positivity

theorem strength_continuous (y : Lines) : Continuous (strength y) :=
  ((continuous_const.sub (continuous_const.mul ((draw_continuous y.k).pow 2))).pow 2).add
    ((draw_continuous y.f).pow 2) |>.add ((draw_continuous y.g).pow 2)

theorem light_mean {xs : List ℤ} (h : Light xs) :
    (∫ t in (0:ℝ)..π, (draw xs t)^2) = (digit high width (val xs):ℝ)*π / (grid:ℝ)^2 :=
  parseval_scaled high_ok (by decide +kernel) (by decide)
    (by exact_mod_cast grid_pos.ne') (h.signal)

theorem stress_mark {y : Lines} (h : Light y.k) (t : ℝ) :
    Mark high (phase t) (2*width) (2^10*grid^2) (stressNum y)
      (4*(grid:ℝ)^2*(2-3/4*(draw y.k t)^2)) := by
  refine (((Q_mark t).square.scalar 8).sub ((h.signal t).square.scalar 3)).transfer
    rfl (by decide +kernel) rfl ?_
  push_cast
  ring

theorem stress_mean {y : Lines} (h : Light y.k) :
    (∫ t in (0:ℝ)..π, (2-3/4*(draw y.k t)^2)^2) =
      (digit high (2*width) (stressNum y):ℝ) * π / (4*(grid:ℝ)^2)^2 :=
  parseval_scaled high_ok (by decide +kernel) (by decide)
    (by have p : 0 < (grid:ℝ) := by exact_mod_cast grid_pos
        positivity) (stress_mark h)

theorem mean_bound {y : Lines} (h : Bounded y) (cost : MeanSmall y) :
    (∫ t in (0:ℝ)..π, strength y t) ≤ 7*π := by
  let u := fun t => (2-3/4*(draw y.k t)^2)^2
  have a : Continuous u :=
    (continuous_const.sub (continuous_const.mul ((draw_continuous y.k).pow 2))).pow 2
  have b : Continuous (fun t => draw y.f t ^ 2) := (draw_continuous y.f).pow 2
  have c : Continuous (fun t => draw y.g t ^ 2) := (draw_continuous y.g).pow 2
  have ab : Continuous (fun t => u t + draw y.f t ^ 2) := a.add b
  change (∫ t in (0:ℝ)..π, u t + (draw y.f t)^2 + (draw y.g t)^2) ≤ _
  rw [intervalIntegral.integral_add (ab.intervalIntegrable ..)
      (c.intervalIntegrable ..),intervalIntegral.integral_add (a.intervalIntegrable ..)
      (b.intervalIntegrable ..)]
  change (∫ t in (0:ℝ)..π, (2-3/4*(draw y.k t)^2)^2) + _ + _ ≤ _
  rw [stress_mean (y:=y) h.1,light_mean h.2.2.1,light_mean h.2.2.2.1]
  have p : 0 < (grid:ℝ) := by exact_mod_cast grid_pos
  have r : (digit high (2*width) (stressNum y):ℝ) +
      16*grid^2*((digit high width (val y.f):ℝ) + digit high width (val y.g))
      ≤ 7*(16*(grid:ℝ)^4) := by unfold MeanSmall at cost; exact_mod_cast cost
  field_simp
  linarith only [r]

end

section

open Real MeasureTheory
set_option exponentiation.threshold 2048

def exponent (y : Lines) (t : ℝ) := 49/48*clock t + 5/16*∫ x in (0:ℝ)..t, strength y x
def rate (y : Lines) (t : ℝ) := 49/48*(drift t*factor) + 5/16*strength y t

theorem exponent_deriv (y : Lines) (t : ℝ) : HasDerivAt (exponent y) (rate y t) t := by
  have c := strength_continuous y
  have d := intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 t)
    c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt
  exact ((clock_deriv t).const_mul (49/48)).add (d.const_mul (5/16))

theorem clock_bounds (t : ℝ) : 0 ≤ clock t ∧ clock t ≤ terminal := by
  simp only [clock,terminal,wave,factor,Nat.cast_one,one_mul]
  constructor <;> linarith only [Real.neg_one_le_cos (π-t),Real.cos_le_one (π-t)]

theorem exponent_range {y : Lines} (b : Bounded y) (m : MeanSmall y)
    {t : ℝ} (ht : t ∈ Icc 0 π) : 0 ≤ exponent y t ∧ exponent y t ≤ 15 := by
  have a := intervalIntegral.integral_nonneg (f:=strength y) (μ:=volume)
    ht.1 (fun s _ => strength_nonneg y s)
  have c := intervalIntegral.integral_mono_interval (f:=strength y) le_rfl ht.1 ht.2
    (Filter.Eventually.of_forall (strength_nonneg y))
    ((strength_continuous y).intervalIntegrable (μ:=volume) 0 π)
  have d := c.trans (mean_bound b m)
  obtain ⟨p,q⟩ := clock_bounds t
  unfold terminal at q
  unfold exponent
  constructor
  · linarith only [p,a]
  · linarith only [q,d,pi_lt_d2]

theorem exp_bound : exp 15 ≤ 4000000 := by
  have e : exp (1/40) ≤ 40/39 := by
    have h := Real.add_one_le_exp (-(1/40))
    rw [exp_neg] at h
    have p := mul_le_mul_of_nonneg_right h (exp_pos (1/40)).le
    rw [inv_mul_cancel₀ (exp_pos _).ne'] at p
    linarith only [p]
  calc
    exp 15 = exp ((↑(600:ℕ):ℝ)*(1/40)) := by norm_num
    _ = (exp (1/40))^600 := Real.exp_nat_mul _ _
    _ ≤ ((40:ℝ)/39)^600 := pow_le_pow_left₀ (exp_pos _).le e _
    _ ≤ _ := by norm_num

end

end CentroidEscape.Intrinsic
