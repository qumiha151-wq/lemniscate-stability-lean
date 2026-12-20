import SolitonClassification.Reflection.ShortestClosure

/-! # A primitive return on every sufficiently late member of a noncircular family -/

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

structure FirstReturn (p : Profile) (j m n : ℕ) : Prop extends Returned p j m n where
  first : ∀ x : ℝ, 0<x → Function.Periodic p.X x → p.c.period≤x
  least : ∃ L, p.SupportLap L ∧ p.c.period=n*(p.A*L) ∧
    (∀ v, p.SupportLap v → L≤v) ∧ RationalTurn (p.totalTurn L) m n

theorem Journey.first (p : Journey) (b : p.Primitive) {m n : ℕ} (h : RationalTurn p.turn m n) :
    FirstReturn (p.realize h) p.j m n := by
  refine ⟨p.returned h,fun _ i q => p.first_closed b h i q,
    p.length/(p.realize h).A,p.support_period _ _,?_,p.least_lap b h,?_⟩
  · rw [mul_div_cancel₀ _ (p.realize h).Ap.ne'];rfl
  rw [Journey.realize,p.lap_turn]
  exact h

namespace Sequence
variable {a : ℝ} {P : ℕ → Journey} (b : Sequence a P)
include b

theorem primitive : ∀ᶠ j in atTop, (P j).Primitive :=
  b.ordered.mono fun _ h => Journey.first_period _ h

theorem first : ∀ᶠ j in atTop, ∀ {m n : ℕ} (h : RationalTurn (P j).turn m n),
    FirstReturn ((P j).realize h) j m n := by
  filter_upwards [b.primitive,b.index] with j e k m n h
  have v := (P j).first e h
  rw [k] at v
  exact v

end Sequence

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Sequence.first
