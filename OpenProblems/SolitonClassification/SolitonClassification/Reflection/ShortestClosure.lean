import SolitonClassification.Reflection.CurvaturePeriods

/-! # Least support lap and first closed period from the scalar period criterion -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

namespace Journey
variable (p : Journey)

open Phased

theorem tangent_ne (s : ℝ) : p.tangent s≠0 :=
  norm_ne_zero_iff.mp ((p.length_one _).trans_ne one_ne_zero)

theorem tangent_return {a : ℝ} (i : Function.Periodic p.curve a) :
    Function.Periodic p.tangent a := by
  intro t
  have d := (p.curve_d (t+a)).scomp t ((hasDerivAt_id' t).add_const a)
  rw [show (p.curve ∘ fun y => y+a)=p.curve from funext i,one_smul] at d
  exact d.unique (p.curve_d t)

theorem curvature_return {a : ℝ} (i : Function.Periodic p.tangent a) :
    Function.Periodic p.k a := by
  intro t
  have d := (p.tangent_d (t+a)).scomp t ((hasDerivAt_id' t).add_const a)
  rw [show (p.tangent ∘ fun y => y+a)=p.tangent from funext i,one_smul,i t] at d
  have e := d.unique (p.tangent_d t)
  exact Complex.ofReal_injective
    (mul_right_cancel₀ Complex.I_ne_zero (mul_right_cancel₀ (p.tangent_ne t) e))

theorem closed_period_iff (u : p.Primitive) {a : ℝ} (b : 0<a) :
    Function.Periodic p.curve a ↔
      ∃ n : ℕ, 1≤n ∧ a=n*p.length ∧ spin (n*p.turn)=1 := by
  constructor
  · intro i
    have j := p.tangent_return i
    obtain ⟨n,k,d⟩ := u _ b (p.curvature_return j)
    refine ⟨n,k,d,mul_right_cancel₀ (p.tangent_ne 0) ?_⟩
    rw [←repeat_spin p.tangent_step n,←d,j _,one_mul]
  rintro ⟨n,_,rfl,e⟩
  exact (p.rotates e).1

variable {m n : ℕ} (u : p.Primitive) (h : RationalTurn p.turn m n)
include u

theorem least_lap (v : ℝ) (a : (p.realize h).SupportLap v) :
    p.length/(p.realize h).A≤v := by
  have d := (p.realize h).Ap
  obtain ⟨r,k,e⟩ := u _ (mul_pos d a.positive) a.k
  rw [div_le_iff₀ d,mul_comm v,e]
  exact le_mul_of_one_le_left p.length_pos.le (by exact_mod_cast k)

include h
theorem first_closed {x : ℝ} (i : 0<x) (c : Function.Periodic (p.realize h).X x) :
    (p.realize h).c.period≤x := by
  rw [realize,p.profile_X] at c
  obtain ⟨r,k,e,y⟩ := (p.closed_period_iff u i).mp c
  rw [e]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_dvd k (h.divides y) :
    (n:ℝ)≤r) p.length_pos.le

end Journey

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Journey.least_lap
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Journey.first_closed
