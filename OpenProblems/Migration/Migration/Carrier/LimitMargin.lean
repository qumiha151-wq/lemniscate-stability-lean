import Migration.Carrier.SeparatingLine

/-! # Transfer a strict limiting inequality to all sufficiently high frequencies -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Gap
open Repeat
variable {v : ℂ} {X Y U V : ℝ → ℂ} {a b c r B : ℝ}
variable {D : ℕ → ℝ → ℂ} {η : ℕ → ℝ} {C : ℝ}

theorem Start.margin (h : Start U D C η) (u : ‖v‖ = 1) (w : Continuous V)
    (g : B*(Repeat.length U/drift) < gap v U V) :
    ∃ r δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      ∀ Y, Continuous Y → Near Y V δ → Window v r B δ (Repeat.normalize n (D n)) Y := by
  let δ := (gap v U V - B*(Repeat.length U/drift))/6
  have p : 0 < δ := div_pos (sub_pos.mpr g) (by norm_num)
  have k := (h.length.const_mul B).eventually_lt_const (lt_add_of_pos_right _ p)
  refine ⟨top v U + 2*δ,δ,p,?_⟩
  filter_upwards [h.embedded,h.near p,k] with n e q l Y d m
  refine ⟨u,e,d,?_,?_⟩
  · linarith [q.top_le u e.reg.continuous h.ref.reg.continuous]
  have b : gap v U V = 6*δ + B*(Repeat.length U/drift) := by unfold δ; ring
  unfold gap at b
  linarith [m.bottom_le u d w]

theorem Start.events (h : Start U D C η) (u : ‖v‖ = 1) (w : Continuous V)
    (g : B*(Repeat.length U/drift) < gap v U V)
    {A : Type} {F : ℕ → A → ℝ → ℂ}
    (d : ∀ᶠ n in atTop, ∀ t, Continuous (F n t))
    (j : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ t, Near (F n t) V δ) :
    ∃ r δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ t,
      Window v r B δ (Repeat.normalize n (D n)) (F n t) ∧
      B < gap v (Repeat.normalize n (D n)) (F n t) / Repeat.length (Repeat.normalize n (D n)) := by
  obtain ⟨r,δ,p,k⟩ := h.margin u w g
  refine ⟨r,δ,p,?_⟩
  filter_upwards [k,d,j δ p] with n f c m t
  have q := f _ (c t) (m t)
  exact ⟨q,q.ratio p.le⟩

end Gap

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Gap.Start.margin
#print axioms MigrationGeometry.Carrier.Gap.Start.events
