import Migration.Carrier.DirectionalGap

/-! # One-sided control of the two images suffices, with no choice of parametrization -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Gap
open Repeat
variable {v : ℂ} {X Y U V : ℝ → ℂ} {a b c r B : ℝ}

/-- Every point of the observed curve is close to some point of the reference. -/
def Near (X U : ℝ → ℂ) (r : ℝ) := ∀ x ∈ cell, ∃ y ∈ cell, dist (X x) (U y) ≤ r

theorem Near.of_same (h : ∀ x ∈ cell, dist (X x) (U x) ≤ r) : Near X U r :=
  fun x hx => ⟨x,hx,h x hx⟩

theorem Near.trans (h : Near X Y a) (k : Near Y U b) : Near X U (a+b) := by
  intro x hx
  obtain ⟨y,u,d⟩ := h x hx
  obtain ⟨z,w,e⟩ := k y u
  exact ⟨z,w,(dist_triangle _ _ _).trans (add_le_add d e)⟩

theorem Near.top_le (h : Near X U a) (u : ‖v‖ = 1) (c : Continuous X) (d : Continuous U) :
    top v X ≤ top v U + a := by
  obtain ⟨x,hx,t⟩ := (has_top v c).1
  obtain ⟨y,hy,k⟩ := h _ hx
  linarith [(has_top v d).2 y hy, (abs_le.mp ((lip u _ _).trans k)).2]

theorem Near.bottom_le (h : Near X U a) (u : ‖v‖ = 1) (c : Continuous X) (d : Continuous U) :
    bottom v U - a ≤ bottom v X := by
  obtain ⟨x,hx,t⟩ := (has_bottom v c).1
  obtain ⟨y,hy,k⟩ := h _ hx
  linarith [(has_bottom v d).2 y hy, (abs_le.mp ((lip u _ _).trans k)).1]

theorem loss (u : ‖v‖ = 1) (h : Near X U a) (k : Near Y V b)
    (x : Continuous X) (y : Continuous Y) (s : Continuous U) (t : Continuous V) :
    gap v U V - (a+b) ≤ gap v X Y := by
  unfold gap
  linarith [h.top_le u x s,k.bottom_le u y t]

end Gap

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Gap.loss
