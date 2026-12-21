import Migration.Carrier.ChooseOrientation

/-! # Transfer an embedded free crossing to any signed degree and prescribed total length -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Degree
open Gap Repeat
variable {F : ℝ → ℝ → ℂ} {X Y : ℝ → ℂ} {c x s t T : ℝ} {m n : ℤ}

variable {B L r δ : ℝ} {v : ℂ}

def FreeTarget (n : ℤ) (B L : ℝ) :=
  ∃ T : ℝ, ∃ G : ℝ → ℝ → ℂ, Evolution freeSpeed T G ∧
    (∀ t ∈ Icc 0 T, Turns (G t) n) ∧ (Embedded (G 0) ↔ |n| = 1) ∧
    length (G 0) = L ∧ B * L < gap (-Complex.I) (G 0) (G T) ∧
    ∀ x, 0 < (G 0 x).im ∧ (G T x).im < -(B*L) ∧ (G T x).im < 0

theorem prescribe (p : Evolution freeSpeed T F) (d : n ≠ 0) (l : 0 < L) (u : 0 ≤ B)
    (w : Window v r (B*|(n:ℝ)|) δ (F 0) (F T)) (k : 0 ≤ δ) : FreeTarget n B L := by
  have a : 0 < |(n:ℝ)| := abs_pos.mpr (by exact_mod_cast d)
  obtain ⟨R,G,c,e,g,y,z⟩ := free_prescribe p w (mul_nonneg u a.le) k (div_pos l a)
  obtain ⟨m,j,f,s,h⟩ := choose_lap e d
  have b := free_laps c j
  have q : B * |(n:ℝ)| * (L / |(n:ℝ)|) = B*L := by field_simp
  rw [q] at y
  refine ⟨_,_,b,fun _ i => preserve b.slab (left_mem_Icc.mpr b.pos.le) s i,h,?_,?_,?_⟩
  · rw [covers,lap_length e.per e.reg j,f,g,mul_div_cancel₀ _ a.ne']
  · rw [covers,covers,lap_gap e.per (c.per _ (right_mem_Icc.mpr c.pos.le)) j]
    exact y
  intro x
  rw [← q]
  exact z (m*x)

theorem all_targets (o : ∀ D : ℝ, 0 < D → ∃ T F v r δ, 0 ≤ δ ∧ Evolution freeSpeed T F ∧
      Window v r D δ (F 0) (F T)) (d : n ≠ 0) (l : 0 < L) (u : 0 < B) :
    FreeTarget n B L := by
  obtain ⟨_,_,_,_,_,k,p,w⟩ := o _ (mul_pos u (abs_pos.mpr (by exact_mod_cast d : (n:ℝ) ≠ 0)))
  exact prescribe p d l u.le w k

end Degree

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Degree.prescribe
#print axioms MigrationGeometry.Carrier.Degree.all_targets
