import BernoulliFlow.UnitJets

/-! # The fixed comparison also controls the derivative at the moving origin -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000

namespace BernoulliFlow


namespace Evolution

open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open ClosedSimilarity ClosedSimilarity.Turning OneTurnFlow
open Contraction Entry

open Smoothing (slice slice_eq Family)
variable {c : ForwardImmersion} {s t : ℝ}

def Aligned (c : ForwardImmersion) (b : ℝ) :=
  TendstoUniformly (bend c) (fun x => K (x+b)) atTop

theorem moving0 (c : ForwardImmersion) (t x : ℝ) :
    (movingJ c).f t 0 x=tau*bend c t (tau*x) := by
  dsimp only [movingJ,family];rw [zeroJ,Nat.zero_add,pow_one];rfl

theorem fixed0 (b t x : ℝ) :
    (fixedJ b).f t 0 x=tau*K (tau*x+b) := by
  dsimp only [fixedJ,family];rw [ref_zero,Nat.zero_add,pow_one]

variable {b : ℝ}

theorem Aligned.energy (h : Aligned c b) :
    Tendsto (((movingJ c).diff (fixedJ b)).energy 0) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  have j := Metric.tendstoUniformly_iff.mp h (√(ε/2)/tau)
    (div_pos (sqrt_pos_of_pos (half_pos ep)) tp)
  filter_upwards [j] with t i
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (Family.nn _ _ _)]
  have p (x : ℝ) : |((movingJ c).diff (fixedJ b)).f t 0 x|≤√(ε/2) := by
    simp only [Family.diff,Pi.sub_apply,moving0,fixed0,←mul_sub,abs_mul,abs_of_pos tp]
    have u := i (tau*x)
    rw [dist_comm,Real.dist_eq,lt_div_iff₀ tp,mul_comm] at u
    exact u.le
  have y := energy_le _ _ _ p
  rw [sq_sqrt (half_pos ep).le] at y
  exact y.trans_lt (half_lt_self ep)

theorem Aligned.value (h : Aligned c b) :
    Tendsto (fun t => κ c t (offset c t)) atTop (𝓝 (K b)) := by
  have i := TendstoUniformly.tendsto_at h 0
  simpa only [bend,zero_add] using i

theorem Aligned.slope (h : Aligned c b) (a : Inside c s) :
    Tendsto (fun t => κ₁ c t (offset c t)) atTop (𝓝 (D b)) := by
  have i := (Family.smooth_limit _ (Family.diff_controlled _ _ a.moving_controlled
    (fixed_controlled b)) h.energy 1).tendsto_at (left_mem_Icc.mpr zero_le_one)
  have q := (i.div_const (tau^2)).add_const (D b)
  rw [zero_div,zero_add] at q
  apply q.congr'
  filter_upwards with t
  simp only [Family.diff,Pi.sub_apply,movingJ,family,fixedJ,mul_zero,zero_add,
    ref_one,oneJ]
  field_simp [tp.ne']
  ring
end Evolution

end BernoulliFlow

#print axioms BernoulliFlow.Evolution.Aligned.energy
#print axioms BernoulliFlow.Evolution.Aligned.slope
