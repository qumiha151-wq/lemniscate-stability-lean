import LengthGrowth.TwoEnds.ProductLoad
import LengthGrowth.ActualFlow.BellBound

/-! # Uniform square integrability of the slope of the truncated front -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows
open Join Quarter Cut Closing
open Real
open LengthGrowth.Inflections
namespace Motion

variable {a : Profile} {R m l w A B C η s t : ℝ} {n : ℤ}
variable {u v : ℝ → ℝ} {d : LowJet}

variable {L : ℝ → ℝ}

variable {x y : Sources}


open Chart
namespace Gauge

variable {F G : Surface a η C} {U V : Budget a η C}

theorem exponential_cap (hu : Continuous u) (hA : 0 ≤ A)
    (e : ∀ s ∈ Icc 0 l, |u s| ≤ A*exp (-(1/64)*s)) : NormCap l (A*sqrt 32) u := by
  have j : -(1/32 : ℝ) < 0 := by norm_num
  have p : IntegrableOn (fun s => A^2 * exp (-(1/32)*s)) (Ioi (0:ℝ)) :=
    (integrableOn_exp_mul_Ioi j 0).const_mul _
  have i : Ioc 0 l ⊆ Ioi (0:ℝ) := fun _ b => b.1
  refine ⟨hu,?_⟩
  rw [endNorm,sqrt_le_iff]
  refine ⟨by positivity,(setIntegral_mono_on (hu.pow 2).integrableOn_Ioc
    (p.mono_set i) measurableSet_Ioc ?_).trans ?_⟩
  · intro x hx
    change (u x)^2 ≤ _
    refine (sq_le_sq' (abs_le.mp (e x ⟨hx.1.le,hx.2⟩)).1
      (abs_le.mp (e x ⟨hx.1.le,hx.2⟩)).2).trans_eq ?_
    rw [mul_pow,sq (exp _),← exp_add]
    congr 2
    ring
  · apply (setIntegral_mono_set p (Eventually.of_forall fun _ => by dsimp; positivity)
      (Eventually.of_forall fun _ => @i _)).trans
    rw [integral_const_mul,integral_exp_mul_Ioi j,mul_pow,Real.sq_sqrt (by norm_num)]
    norm_num

theorem slope_cap (h : Matching.Front a) :
    ∃ A : ℝ, 0 < A ∧ ∀ l, 1 ≤ l → NormCap l A (deriv (truncated a l)) := by
  obtain ⟨P,p,j⟩ := front_jet_decay h
  obtain ⟨B,b,g⟩ := truncated_jet_compare h
  refine ⟨(P+B)*sqrt 32,by positivity,fun l hl =>
    exponential_cap ((truncated_smooth a _).continuous_deriv (by simp)) (by positivity) ?_⟩
  intro s hs
  have v := j 1 (by decide) s hs.1
  rw [iteratedDeriv_one,deriv_sub_const] at v
  have w := (g l hl 1 (by decide) s hs.1).2.2
  rw [iteratedDeriv_one,iteratedDeriv_one] at w
  have n := norm_le_norm_sub_add (deriv (truncated a l) s) (deriv a.k s)
  simp only [Real.norm_eq_abs] at n
  refine n.trans ?_
  rw [add_mul,add_comm (P*_)]
  exact add_le_add (w.trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (by linarith [hs.2])) b.le))
    (v.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [hs.1])) p.le))

end Gauge
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Gauge.exponential_cap
#print axioms LengthGrowth.TwoEnds.Motion.Gauge.slope_cap
