import SolitonClassification.Reflection.FreeShooting

/-! # Lifting eventual reduced turn data to a single sequence of actual profiles -/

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

namespace Axes

theorem choose_tail {E : Type} (F : ℕ → E → Prop)
    (h : ∀ᶠ j in atTop, ∃ t, F j t) :
    ∃ u : ℕ → E, ∀ᶠ j in atTop, F j (u j) := by
  classical
  obtain ⟨_,b,_⟩ := h.exists
  let u (j : ℕ) := if p : ∃ t, F j t then p.choose else b
  refine ⟨u,?_⟩
  filter_upwards [h] with j p
  rw [show u j=p.choose from dif_pos p]
  exact p.choose_spec

structure Laps (a : ℝ) (P : ℕ → Journey) (M N : ℕ → ℕ) (X : ℕ → Profile) : Prop
    extends Sequence a P where
  closed : ∀ᶠ j in atTop, ∃ h : RationalTurn (P j).turn (M j) (N j), X j=(P j).realize h

variable {a : ℝ} {P : ℕ → Journey} {M N : ℕ → ℕ} {X : ℕ → Profile}

theorem lift_laps (s : Sequence a P)
    (h : ∀ᶠ j in atTop, RationalTurn (P j).turn (M j) (N j)) :
    ∃ X, Laps a P M N X := by
  obtain ⟨X,l⟩ := choose_tail
    (fun j q => ∃ h : RationalTurn (P j).turn (M j) (N j), q=(P j).realize h)
    (h.mono fun _ k => ⟨_,k,rfl⟩)
  exact ⟨X,s,l⟩

theorem selected_laps :
    ∃ (P : ℕ → Journey) (X : ℕ → Profile), Laps target P (fun _ => 1) (fun _ => 2) X := by
  obtain ⟨P,s,e⟩ := half_family
  exact ⟨P,lift_laps s (e.mono fun _ h => h.symm ▸ half_turn)⟩

end Axes

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Axes.selected_laps
