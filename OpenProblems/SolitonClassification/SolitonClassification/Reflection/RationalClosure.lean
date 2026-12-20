import SolitonClassification.Reflection.ReflectedProfile

/-! # Rational turns, stress bound and exact inflection counts on the closed period -/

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

namespace RationalTurn
variable {α : ℝ} {m n : ℕ} (h : RationalTurn α m n)
include h

theorem equation : n*α=(m:ℝ)*(2*π) := by
  have d := h.2.1
  rw [h.2.2.2];field_simp

theorem closes : spin (n*α)=1 := by
  apply spin_integral.mpr
  exact ⟨(m:ℤ),by simpa using h.equation⟩

theorem divides {r : ℕ} (v : spin (r*α)=1) : n∣r := by
  obtain ⟨b,l⟩ := spin_integral.mp v
  have e : (m:ℝ)*r=(n:ℝ)*b := by
    apply mul_right_cancel₀ (show (2*π:ℝ)≠0 by positivity)
    linear_combination (n:ℝ)*l-(r:ℝ)*h.equation
  apply Int.natCast_dvd_natCast.mp
  apply h.2.2.1.symm.isCoprime.dvd_of_dvd_mul_left
  exact ⟨b,by exact_mod_cast e⟩

end RationalTurn

namespace Journey
variable (p : Journey) {m n : ℕ} (h : RationalTurn p.turn m n)

def realize := p.profile h.2.1 h.closes

include h

theorem real_turn :
    (∫ s in (0:ℝ)..(p.realize h).c.period, (p.realize h).c.k s)=m*(2*π) :=
  (p.total _).trans h.equation

theorem zeros (s : ℝ) :
    (Ico s (s+(p.realize h).c.period) ∩ {x | (p.realize h).c.k x=0}).Finite ∧
      (Ico s (s+(p.realize h).c.period) ∩ {x | (p.realize h).c.k x=0}).ncard=2*p.j*n :=
  p.counts (Z:={x | p.k x=0}) (fun _ a => a.1) Subset.rfl n s

theorem inflections (s : ℝ) :
    (Ico s (s+(p.realize h).c.period) ∩ crossings (p.realize h).c.k).ncard=2*p.j*n :=
  p.regular_crossings n s

theorem stress_lower : p.R^2≤(p.realize h).H := p.peak_le _ _

end Journey

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.RationalTurn.divides
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Journey.real_turn
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Journey.zeros
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Journey.inflections
