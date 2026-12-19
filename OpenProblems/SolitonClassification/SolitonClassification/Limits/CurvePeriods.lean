import SolitonClassification.Limits.PrimitiveBranch

/-! # A period of the position function must return the tangent and curvature -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

namespace ArcData
variable (r : ArcData)

theorem tangent_ne (s : ℝ) : r.tangent s≠0 :=
  norm_ne_zero_iff.mp ((r.unit _).trans_ne one_ne_zero)

theorem tangent_return {a : ℝ} (i : Function.Periodic r.curve a) :
    Function.Periodic r.tangent a := by
  intro t
  have d := (r.curve_d (t+a)).scomp t ((hasDerivAt_id' t).add_const a)
  rw [show (r.curve ∘ fun y => y+a)=r.curve from funext i,one_smul] at d
  exact d.unique (r.curve_d t)

theorem curvature_return {a : ℝ} (i : Function.Periodic r.tangent a) :
    Function.Periodic r.k a := by
  intro t
  have d := (r.tangent_d (t+a)).scomp t ((hasDerivAt_id' t).add_const a)
  rw [show (r.tangent ∘ fun y => y+a)=r.tangent from funext i,one_smul,i t] at d
  have e := d.unique (r.tangent_d t)
  exact Complex.ofReal_injective
    (mul_right_cancel₀ Complex.I_ne_zero (mul_right_cancel₀ (r.tangent_ne t) e))

theorem closed_period_iff {a : ℝ} (b : 0<a) :
    Function.Periodic r.curve a ↔
      ∃ n : ℕ, 1≤n ∧ a=n*r.length ∧ spin (n*r.turn)=1 := by
  constructor
  · intro i
    have j := r.tangent_return i
    obtain ⟨n,k,d⟩ := r.primitive b (r.curvature_return j)
    refine ⟨n,k,d,mul_right_cancel₀ (r.tangent_ne 0) ?_⟩
    rw [←repeat_spin r.tangent_step n,←d,j _,one_mul]
  rintro ⟨n,_,rfl,e⟩
  exact (r.rotates e).1

end ArcData

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.ArcData.closed_period_iff
