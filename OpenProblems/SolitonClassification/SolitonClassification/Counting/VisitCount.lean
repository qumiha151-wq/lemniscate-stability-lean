import SolitonClassification.Counting.PairUniqueness

/-! # The entire set of visits admits finite addresses and unique transverse partners. -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Sheets
open Cycles Cycles.Discrete Reflection SlowStress Mirror

namespace Counting
open Series

def DoubleOnly (p : Profile) := ∀ ⦃s t⦄, Collision p s t →
  Transverse p s t ∧ ∀ ⦃u⦄, Collision p s u → t=u

variable {p : Profile} {g : p.slow.Chart} {N M : ℕ} {d : ℝ}
    (h : Grid g d N M) (j : 0<N) (v : p.Runs g p.length M) (b : Nat.Coprime N M)
include h j v b

theorem Grid.double_only : DoubleOnly p := by
  intro s t z
  obtain ⟨i,a⟩ := h.cover j v z
  refine ⟨(h.collision a).2,?_⟩
  intro u w
  obtain ⟨k,c⟩ := h.cover j v w
  obtain rfl := h.address v b a c
  exact (h.unique a c).2

theorem Grid.visit_count : (visits p).Finite ∧ (visits p).ncard=2*M*(N-1) := by
  choose s t a using h.realized
  have e : BijOn s univ (visits p) := by
    refine ⟨fun i _ => ⟨t i,(h.collision (a i)).1⟩,?_,?_⟩
    · intro i _ k _ z
      exact h.address v b (a i) (z.symm ▸ a k : Encodes g d k (s i) (t k))
    · rintro x ⟨y,w⟩
      obtain ⟨i,u⟩ := h.cover j v w
      exact ⟨i,mem_univ _,(h.unique (a i) u).1⟩
  refine ⟨by rw [←e.image_eq,image_univ];exact finite_range s,?_⟩
  rw [←e.ncard_eq,ncard_univ,Nat.card_prod,Nat.card_fin,Nat.card_fin]

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.Grid.visit_count
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.Grid.double_only
