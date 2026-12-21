import Migration.Carrier.DerivativeErrors

/-! # Extrema on a period and separation in a prescribed direction -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Gap
open Repeat
variable {v : ℂ} {X Y U V : ℝ → ℂ} {a b c r B : ℝ}

def height (v z : ℂ) := (conj v*z).re
def top (v : ℂ) (X : ℝ → ℂ) := sSup ((height v ∘ X) '' cell)
def bottom (v : ℂ) (X : ℝ → ℂ) := sInf ((height v ∘ X) '' cell)
def gap (v : ℂ) (X Y : ℝ → ℂ) := bottom v Y - top v X

theorem lip (u : ‖v‖ = 1) (x y : ℂ) : |height v x - height v y| ≤ dist x y := by
  rw [height,height,← Complex.sub_re,← mul_sub,dist_eq_norm]
  exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul,Complex.norm_conj,u,one_mul])

theorem height_continuous (v : ℂ) (h : Continuous X) : Continuous (height v ∘ X) :=
  Complex.continuous_re.comp (continuous_const.mul h)

theorem has_top (v : ℂ) (h : Continuous X) :
    (∃ x ∈ cell, top v X = height v (X x)) ∧ ∀ x ∈ cell, height v (X x) ≤ top v X := by
  obtain ⟨x,hx,k⟩ := cell_compact.exists_isMaxOn ⟨0,left_mem⟩
    (height_continuous v h).continuousOn
  have j : IsGreatest ((height v ∘ X) '' cell) (height v (X x)) := by
    refine ⟨⟨x,hx,rfl⟩,?_⟩
    rintro _ ⟨y,q,rfl⟩
    exact k q
  rw [top,j.csSup_eq]
  exact ⟨⟨x,hx,rfl⟩,fun _ q => k q⟩

theorem has_bottom (v : ℂ) (h : Continuous X) :
    (∃ x ∈ cell, bottom v X = height v (X x)) ∧ ∀ x ∈ cell, bottom v X ≤ height v (X x) := by
  obtain ⟨x,hx,k⟩ := cell_compact.exists_isMinOn ⟨0,left_mem⟩
    (height_continuous v h).continuousOn
  have j : IsLeast ((height v ∘ X) '' cell) (height v (X x)) := by
    refine ⟨⟨x,hx,rfl⟩,?_⟩
    rintro _ ⟨y,q,rfl⟩
    exact k q
  rw [bottom,j.csInf_eq]
  exact ⟨⟨x,hx,rfl⟩,fun _ q => k q⟩

theorem strict_iff (v : ℂ) (h : Continuous X) (k : Continuous Y) :
    a < gap v X Y ↔ ∀ x ∈ cell, ∀ y ∈ cell, a < height v (Y y) - height v (X x) := by
  obtain ⟨⟨x,hx,j⟩,p⟩ := has_top v h
  obtain ⟨⟨y,hy,l⟩,q⟩ := has_bottom v k
  refine ⟨fun g s u t w => g.trans_le (sub_le_sub (q t w) (p s u)),fun g => ?_⟩
  rw [gap,l,j]
  exact g _ hx _ hy

end Gap

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Gap.strict_iff
