import BernoulliFlow.FixedPhase

/-! # Arclength frames with the transported origin on the unit interval -/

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

def family (j : ℕ → Field) (u : ℝ → ℝ)
    (d : ∀ n t x,HasDerivAt (j n t) (j (n+1) t x) x)
    (p : ∀ n t,Function.Periodic (j n t) tau) : Family where
  f t n x := tau^(n+1)*j n t (tau*x+u t)
  d t n x := by
    apply (((d n t (tau*x+u t)).comp x
      ((hasDerivAt_const_mul tau).add_const (u t))).const_mul _).congr_deriv
    rw [pow_succ _ (n+1)];ring
  ends t n := by rw [mul_one,mul_zero,zero_add,add_comm tau,p n t]

def movingJ (c : ForwardImmersion) := family (curveJ c) (offset c) (curveJ_d c) (curveJ_p c)
def fixedJ (b : ℝ) := family (fun n _ => refJ n) (fun _ => b)
  (fun n _ => refJ_d n) (fun n _ => refJ_p n)

theorem energy_le (u : Family) (n : ℕ) (t : ℝ) {M : ℝ}
    (h : ∀ x, |u.f t n x|≤M) : u.energy n t≤M^2 := by
  have i := intervalIntegral.integral_mono_on (μ:=volume) (a:=(0:ℝ)) (b:=1)
    (f:=fun x => u.f t n x^2) (g:=fun _ => M^2) zero_le_one
    (((u.c t n).fun_pow 2).intervalIntegrable ..) (continuous_const.intervalIntegrable ..)
    (fun x _ => sq_le_sq.mpr ((h x).trans (le_abs_self M)))
  simpa only [Family.energy,intervalIntegral.integral_const,sub_zero,smul_eq_mul,one_mul] using i

theorem family_controlled {j : ℕ → Field} (u : ℝ → ℝ)
    (d : ∀ n t x,HasDerivAt (j n t) (j (n+1) t x) x)
    (p : ∀ n t,Function.Periodic (j n t) tau)
    (g : ∀ n,Bounded (j n)) : (family j u d p).Controlled := by
  intro n
  obtain ⟨M,_,m⟩ := g n
  refine ⟨(tau^(n+1)*M)^2,?_⟩
  filter_upwards [m] with t i
  apply energy_le
  intro x
  dsimp only [family]
  rw [abs_mul,abs_of_pos (pow_pos tp _)]
  exact mul_le_mul_of_nonneg_left (i _) (pow_pos tp _).le

theorem fixed_controlled (b : ℝ) : (fixedJ b).Controlled := by
  apply family_controlled
  intro n
  obtain ⟨v,h⟩ := periodic_max (refJ_p n) (refJ_c n)
  exact ⟨|refJ n v|+1,by positivity,
    Eventually.of_forall (fun _ x => (h x).trans (le_add_of_nonneg_right zero_le_one))⟩

theorem Inside.moving_controlled (a : Inside c s) : (movingJ c).Controlled :=
  family_controlled _ _ _ a.jetBound
end Evolution

end BernoulliFlow

#print axioms BernoulliFlow.Evolution.fixed_controlled
#print axioms BernoulliFlow.Evolution.Inside.moving_controlled
