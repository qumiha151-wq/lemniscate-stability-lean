import SolitonClassification.Mirror.SeparateChoices

/-! # Simultaneous existence of two distinct images for all sufficiently large coprime counts -/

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

open ShapeMoments.Shooting

theorem four_packets {N : ℕ} (i : 0<N) (B : ℝ) {δ ε : ℝ} (d : δ<target^2) (b : 0<ε) :
    ∀ᶠ M in atTop, Nat.Coprime N M → ∀ σ a, Sign σ → Axis a →
      ∃ p, Packet σ a B δ ε N M p := by
  obtain ⟨_,_,j,_⟩ := four_closures i (show Sign 1 from .inl rfl) high
  obtain ⟨_,_,k,_⟩ := four_closures i (show Sign 1 from .inl rfl) low
  obtain ⟨_,_,r,_⟩ := four_closures i (show Sign (-1) from .inr rfl) high
  obtain ⟨_,_,s,_⟩ := four_closures i (show Sign (-1) from .inr rfl) low
  filter_upwards [j.packets B d b,k.packets B d b,r.packets B d b,s.packets B d b]
    with M w x y z v σ a h l
  rcases h with rfl|rfl <;> rcases axes.mp l with rfl|rfl
  · exact ⟨_,w v⟩
  · exact ⟨_,x v⟩
  · exact ⟨_,y v⟩
  exact ⟨_,z v⟩

theorem two_shapes {N : ℕ} (i : 0<N) (B : ℝ) {δ ε : ℝ} (d : δ<target^2)
    (b : 0<ε) (e : ε≤margin) :
    ∀ᶠ M in atTop, Nat.Coprime N M →
      ∃ p q, ∃ v : Packet 1 target B δ ε N M p,
        ∃ u : Packet (otherSign M) (otherAxis M) B δ ε N M q,
          ¬Related (range v.wind.actual.X) (range u.wind.actual.X) := by
  filter_upwards [four_packets i B d b] with M h c
  have s : Sign (otherSign M) := by
    rw [otherSign];split
    · exact .inr rfl
    exact .inl rfl
  obtain ⟨p,v⟩ := h c 1 target (.inl rfl) high
  obtain ⟨q,u⟩ := h c _ _ s (other_axis M)
  exact ⟨p,q,v,u,separate v u e⟩

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.four_packets
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.two_shapes
