import Migration.Carrier.PrescribedLength

/-! # A criterion for free migration using only first derivative control at the start -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Gap
open Repeat
variable {v : ℂ} {X Y : ℝ → ℂ} {a r B R : ℝ}

/-- Smoothness at positive times is enough. The early part need not extend
as a smooth solution across the original initial time. -/
theorem smooth_event {F : ℝ → ℝ → ℂ}
    (h : Slab R F) (d : NormalLaw freeSpeed R F)
    (m : ContDiffOn ℝ ∞ (Function.uncurry F) (Ioc 0 R ×ˢ (univ : Set ℝ)))
    (w : Window v r B a (F 0) (F R)) :
    ∃ T G, Evolution freeSpeed T G ∧ Window v r B a (G 0) (G T) := by
  obtain ⟨s,j⟩ := h.choose w h.pos
  exact ⟨_,_,j.evolution h d m⟩

theorem free_from_slices {U V : ℝ → ℂ} {D : ℕ → ℝ → ℂ} {η R : ℕ → ℝ}
    {F : ℕ → ℝ → ℝ → ℂ} {C : ℝ} (h : Start U D C η) (u : ‖v‖ = 1)
    (w : Continuous V) (g : B*(length U/drift) < gap v U V)
    (z : ∀ᶠ n in atTop, Slab (R n) (F n))
    (d : ∀ᶠ n in atTop, NormalLaw freeSpeed (R n) (F n))
    (m : ∀ᶠ n in atTop,
      ContDiffOn ℝ ∞ (Function.uncurry (F n)) (Ioc 0 (R n) ×ˢ (univ : Set ℝ)))
    (i : ∀ᶠ n in atTop, F n 0 = Repeat.normalize n (D n))
    (j : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, Near (F n (R n)) V δ) :
    ∃ T G r a, 0 < a ∧ Evolution freeSpeed T G ∧ Window v r B a (G 0) (G T) := by
  obtain ⟨r,a,p,e⟩ := h.margin u w g
  obtain ⟨n,k,b,l,y,q,f⟩ := (z.and (d.and (m.and (i.and (e.and (j a p)))))).exists
  have t : Window v r B a (F n 0) (F n (R n)) := by
    rw [y]
    exact q _ (trace k.reg (right_mem_Icc.mpr k.pos.le)).continuous f
  obtain ⟨T,G,s,v⟩ := smooth_event k b l t
  exact ⟨T,G,r,a,p,s,v⟩

end Gap

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Gap.smooth_event
#print axioms MigrationGeometry.Carrier.Gap.free_from_slices
