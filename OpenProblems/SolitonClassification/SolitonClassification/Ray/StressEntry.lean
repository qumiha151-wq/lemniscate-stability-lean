import SolitonClassification.Ray.RadialEnvelope

/-! # A strict negative projection at the start of the transition -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

namespace Jet

/-- Negative of the normalized stress projected onto the normalized position. -/
def entry (z : Jet) := z.b*z.c - z.a^2/2*(1+z.d)

structure Inlet (z : Jet) (q : ℝ) : Prop where
  a : z.a ∈ Icc (31*q/100) (35*q/100)
  b : z.b ∈ Icc (31*q/100) (35*q/100)
  c : z.c ∈ Icc (31*q/100) (35*q/100)
  d : |z.d| ≤ 1/100

theorem Inlet.sign {z : Jet} {q : ℝ} (i : z.Inlet q) (p : 0 < q) :
    q^2/30 < z.entry := by
  have e : 0 ≤ z.a := le_trans (by positivity) i.a.1
  have f : 0 ≤ z.b := le_trans (by positivity) i.b.1
  have h := mul_le_mul i.b.1 i.c.1 (by positivity) f
  have k := pow_le_pow_left₀ e i.a.2 2
  have l : 1+z.d ≤ 101/100 := by linarith only [(abs_le.mp i.d).2]
  have j := mul_le_mul k l (by linarith only [(abs_le.mp i.d).1]) (sq_nonneg _)
  unfold entry
  linarith only [h,j,sq_pos_of_pos p]

end Jet
namespace Strip

variable {x : Shot} {L R q : ℝ} (h : Strip x L R q)

include h

theorem inlet (goal : (x.jet R).u = q) : (x.jet R).Inlet q := by
  have i := right_mem_Icc.mpr h.order
  have z := h.deviation i
  rw [Jet.A,goal] at z
  have v (y : ℝ) (d : (3*y-(x.jet R).u)^2 ≤ 2*(x.jet R).Z) :
      y ∈ Icc (31*q/100) (35*q/100) := by
    rw [goal] at d
    have a : (3*y-q)^2 ≤ (q/20)^2 := by linarith only [z,d,sq_nonneg q]
    have t := sq_le_sq.mp a
    rw [abs_of_pos (div_pos h.positive (by norm_num))] at t
    constructor <;> linarith only [(abs_le.mp t).1,(abs_le.mp t).2,h.positive]
  obtain ⟨a,b,c⟩ := (x.jet R).deviations
  exact ⟨v _ a,v _ b,v _ c,(h.region i).d_small.trans (by norm_num)⟩

theorem projection (goal : (x.jet R).u = q) : q^2/30 < (x.jet R).entry :=
  (h.inlet goal).sign h.positive

end Strip

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Jet.Inlet.sign
#print axioms ClosedSimilarity.Limits.Ray.Strip.projection
