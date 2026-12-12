import LengthGrowth.ActualFlow.ShortDecay
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space
noncomputable section
open scoped ContDiff
open Set Real
namespace LengthGrowth.RotatingFront
open Matching Tail

open MeasureTheory
namespace Quarter
def wedge : Set (ℝ × ℝ) := {z | 0 < z.2 ∧ z.2 < z.1}

def triangle (p q : ℝ → ℝ) :=
  wedge.indicator (fun z => p z.1 * q z.2)

theorem wedge_measurable : MeasurableSet wedge :=
  ((isOpen_lt continuous_const continuous_snd).inter
    (isOpen_lt continuous_snd continuous_fst)).measurableSet

def expTail (d : ℝ) : ℝ → ℝ := (Ioi 0).indicator (fun s => exp (-d*s))

theorem expTail_integrable {d : ℝ} (hd : 0 < d) : Integrable (expTail d) :=
  (integrable_indicator_iff measurableSet_Ioi).mpr (integrableOn_exp_mul_Ioi (neg_neg_of_pos hd) 0)

theorem expTail_nonneg (d s : ℝ) : 0 ≤ expTail d s :=
  indicator_nonneg (fun _ _ => (exp_pos _).le) _

/-- On the integration triangle, the decay from the first variable can
be divided between both variables. This gives a separable majorant. -/
theorem triangle_L2 {p q : ℝ → ℝ} (cp : Continuous p) (cq : Continuous q)
    {C K d : ℝ} (hd : 0 < d) (hp : ∀ s, 0 ≤ s → |p s| ≤ C*exp (-d*s))
    (hq : ∀ r, 0 ≤ r → |q r| ≤ K) :
    MemLp (triangle p q) 2 (volume.prod volume) := by
  have meas : Measurable (triangle p q) :=
    ((cp.measurable.comp measurable_fst).mul
      (cq.measurable.comp measurable_snd)).indicator wedge_measurable
  have ce := expTail_integrable hd
  apply (memLp_two_iff_integrable_sq meas.aestronglyMeasurable).mpr
  apply ((ce.mul_prod ce).const_mul ((C*K)^2)).mono' (meas.pow_const 2).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  rintro ⟨s,r⟩
  change ‖(triangle p q (s,r))^2‖ ≤ (C*K)^2*(expTail d s * expTail d r)
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),triangle]
  by_cases hz : (s,r) ∈ wedge
  · obtain ⟨hr,hrs⟩ := (show 0 < r ∧ r < s from hz)
    have hs := hr.trans hrs
    rw [indicator_of_mem hz,expTail,indicator_of_mem (mem_Ioi.mpr hs),
      indicator_of_mem (mem_Ioi.mpr hr)]
    have h := mul_le_mul (hp s hs.le) (hq r hr.le) (abs_nonneg _)
      ((abs_nonneg _).trans (hp s hs.le))
    rw [←abs_mul, mul_right_comm] at h
    have g := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs,mul_pow (C*K)] at g
    refine g.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    rw [sq]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hrs.le (by linarith))) (exp_pos _).le
  · rw [indicator_of_notMem hz,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (expTail_nonneg ..) (expTail_nonneg ..))

def integralKernel (u : ℝ → ℝ) : ℝ × ℝ → ℝ :=
  triangle (fun s => -2*deriv u s) (fun r => deriv (deriv u) r + u r^3)

end Quarter

theorem Matching.Front.kernel_L2 {a : Profile} (h : Matching.Front a) :
    MemLp (Quarter.integralKernel a.k) 2 (volume.prod volume) := by
  obtain ⟨C,hC⟩ := h.p_decay
  obtain ⟨K,_,hK⟩ := h.bounded_coefficient
  have ck := a.smooth.1.continuous
  have cp := a.smooth.2.1.continuous
  have cf := a.smooth.2.2.1.continuous
  apply Quarter.triangle_L2 (C := 2*C) _ _ (by norm_num : (0:ℝ) < 1/8) _ hK
  · rw [a.k_first]
    fun_prop
  · rw [a.k_second]
    fun_prop
  · intro s hs
    rw [a.k_first,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2),mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC s hs) (by norm_num)

end LengthGrowth.RotatingFront

#print axioms LengthGrowth.RotatingFront.Matching.Front.kernel_L2
