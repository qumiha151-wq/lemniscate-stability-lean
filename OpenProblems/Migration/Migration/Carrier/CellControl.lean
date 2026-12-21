import Migration.Carrier.HeightSeparation

/-! # Joint continuity gives uniform control on a period for general parameter spaces -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Gap
open Repeat
variable {v : ℂ} {X Y U V : ℝ → ℂ} {a b c r B : ℝ}
variable {A : Type} [TopologicalSpace A] {F : A → ℝ → ℂ} {t : A}

theorem uniform_cell (c : Continuous (Function.uncurry F)) (t : A) (p : 0 < a) :
    ∀ᶠ s in 𝓝 t, ∀ x ∈ cell, dist (F s x) (F t x) < a := by
  let D : Set (A × ℝ) := {z | dist (F z.1 z.2) (F t z.2) < a}
  have o : IsOpen D := isOpen_lt (c.dist (c.comp (continuous_const.prodMk continuous_snd)))
    continuous_const
  have j : {t} ×ˢ cell ⊆ D := by
    rintro ⟨s,x⟩ ⟨u,_⟩
    change s = t at u
    subst s
    exact show dist (F t x) (F t x) < a from by rwa [dist_self]
  obtain ⟨u,w,l,_,i,k,m⟩ := generalized_tube_lemma isCompact_singleton cell_compact o j
  filter_upwards [l.mem_nhds (i (mem_singleton t))] with s e x h
  exact m (show (s,x) ∈ u ×ˢ w from ⟨e,k h⟩)

theorem nearby (c : Continuous (Function.uncurry F)) (t : A) (p : 0 < a) :
    ∀ᶠ s in 𝓝 t, Near (F s) (F t) a := by
  filter_upwards [uniform_cell c t p] with s e
  exact Near.of_same fun x j => (e x j).le

theorem periodic_d (h : Function.Periodic X (2*π)) : Function.Periodic (deriv X) (2*π) := by
  intro s
  have a := deriv_comp_add_const X (2*π) s
  rw [show (fun x => X (x+2*π)) = X from funext h] at a
  exact a.symm

theorem reduce (p : Function.Periodic X (2*π)) (q : Function.Periodic Y (2*π))
    (d : ∀ x ∈ cell, dist (X x) (Y x) < a) (s : ℝ) : ‖X s-Y s‖ ≤ a := by
  have m : Function.Periodic (fun x => X x-Y x) (2*π) := fun x => by simp only [p x,q x]
  obtain ⟨x,u,z⟩ := m.exists_mem_Ico period_pos s 0
  rw [zero_add] at u
  rw [show X s-Y s = X x-Y x from z,← dist_eq_norm]
  exact (d x (Ico_subset_Icc_self u)).le

end Gap

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Gap.uniform_cell
#print axioms MigrationGeometry.Carrier.Gap.reduce
