import SolitonClassification.Mirror.SupportGenerator

/-! # Centers of even curvature are the half-lattice of the primitive support period -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Mirror
open Reflection SlowStress

def EvenAt (f : ℝ → ℝ) (s : ℝ) := ∀ x, f (s-x)=f (s+x)

variable (p : Journey)

theorem w_even (s : ℝ) : p.arc.w (-s)=p.arc.w s := by
  let F (t : ℝ) := p.arc.w (-t)=p.arc.w t
  have q : Function.Periodic F 2 := by
    intro x
    unfold F
    rw [neg_add,p.w_p x,p.w_p.neg _]
  have y (t : ℝ) (i : t∈Icc (0:ℝ) 1) : F (-t)=F t := by simp only [F,neg_neg,eq_comm]
  obtain ⟨t,l,k⟩ := Hits.range_even q y s
  exact Eq.mp k.symm (show F t from Hits.w_even _ _ _ l)

theorem k_even (s : ℝ) : p.k (-s)=p.k s := by
  have z : p.parameter (-s)= -p.parameter s := by
    apply p.clock.injective
    rw [p.clock_neg,Journey.parameter,p.clock.apply_symm_apply,p.clock.apply_symm_apply]
  simp only [Journey.k,Function.comp_apply,z,Journey.curvature,Journey.amp,w_even,Journey.U0,
    p.phase_eq,mul_neg,←reflect_at,reflect_U]

theorem even_iff {s : ℝ} : EvenAt p.k s ↔ Function.Periodic p.k (2*s) := by
  constructor
  · intro e t
    rw [show t+2*s=s+(s+t) by ring,←e,show s-(s+t)= -t by ring,k_even]
  intro e x
  rw [show s+x= -(s-x)+2*s by ring,e,k_even]

theorem periods_iff (b : p.Primitive) {t : ℝ} :
    Function.Periodic p.k t ↔ ∃ m : ℤ, t=m*p.length := by
  constructor
  · intro k
    rcases lt_trichotomy 0 t with h|h|h
    · obtain ⟨m,_,y⟩ := b _ h k
      exact ⟨m,by push_cast;exact y⟩
    · exact ⟨0,by rw [Int.cast_zero,zero_mul,h]⟩
    obtain ⟨m,_,y⟩ := b _ (neg_pos.mpr h) k.neg
    exact ⟨-m,by push_cast;linarith⟩
  rintro ⟨m,rfl⟩
  exact p.k_step.int_mul _

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.k_even
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.even_iff
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.periods_iff
