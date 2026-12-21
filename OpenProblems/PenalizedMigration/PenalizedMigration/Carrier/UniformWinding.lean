import PenalizedMigration.Carrier.SignedShortLengths

/-! # An equivalence for all winding numbers and a direct reduction to free geometric slice estimates -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Signed
open Gap Gap.Penalty Repeat Degree RestartDuhamel.Charge
variable {X : ℝ → ℂ} {F : ℝ → ℝ → ℂ} {R T a r B Γ γ δ L : ℝ} {v : ℂ} {n m : ℤ}

theorem Short.example (h : Short n Γ B) :
    ∃ T a U, Target n T Γ B a U := by
  obtain ⟨L,τ,b,_,e,_,_,p⟩ := h
  obtain ⟨U,_,_,t⟩ := p L (right_mem_Ioc.mpr e)
  exact ⟨_,_,U,t⟩

theorem back (p : Short 1 0 B) : Winding.FreeExample B := by
  obtain ⟨t,b,U,h⟩ := p.example
  obtain ⟨G,y,l,_,f,_⟩ := h.flows 0 (left_mem_Icc.mpr le_rfl)
  refine ⟨t,G,-Complex.I,Penalty.free_iff.mp y,by simp,?_,?_⟩
  · rw [l]
    exact h.simple.mpr abs_one
  rw [l]
  exact (lt_add_of_pos_right _ h.margin).trans f

theorem all_iff :
    (∀ B : ℝ, 0 < B → Winding.FreeExample B) ↔
      ∀ n : ℤ, n ≠ 0 → ∀ Γ : ℝ, 0 ≤ Γ → ∀ B : ℝ, 0 < B → Short n Γ B := by
  constructor
  · intro k m r c g b i
    have l : 0 < |(m:ℝ)| := abs_pos.mpr (by exact_mod_cast r)
    exact of_free (k _ (mul_pos i l)) r i.le g
  intro z b h
  exact back (z _ one_ne_zero _ le_rfl b h)

theorem of_slices {U V : ℝ → ℂ} {D : ℕ → ℝ → ℂ} {η S : ℕ → ℝ}
    {G : ℕ → ℝ → ℝ → ℂ} {C : ℝ} (h : Start U D C η) (u : ‖v‖ = 1)
    (w : Continuous V) (g : B * |(n:ℝ)| * (length U/drift) < gap v U V)
    (z : ∀ᶠ j in atTop, Slab (S j) (G j))
    (d : ∀ᶠ j in atTop, NormalLaw freeSpeed (S j) (G j))
    (s : ∀ᶠ j in atTop,
      ContDiffOn ℝ ∞ (Function.uncurry (G j)) (Ioc 0 (S j) ×ˢ (univ : Set ℝ)))
    (i : ∀ᶠ j in atTop, G j 0 = Repeat.normalize j (D j))
    (e : ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, Near (G j (S j)) V δ)
    (l : n ≠ 0) (k : 0 ≤ B) (m : 0 ≤ Γ) : Short n Γ B := by
  obtain ⟨_,_,_,_,p,a,b⟩ := free_from_slices h u w g z d s i e
  exact short a l k b p m

end Signed

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Signed.all_iff
#print axioms MigrationGeometry.Carrier.Signed.of_slices
