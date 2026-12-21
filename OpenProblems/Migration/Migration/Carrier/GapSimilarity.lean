import Migration.Carrier.EmbeddedSimilarity

/-! # Exact gap scaling and invariance of the gap-to-length ratio -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Gap
open Repeat
variable {v : ℂ} {X Y : ℝ → ℂ} {a r B R : ℝ}
namespace Similarity
variable (S : Similarity)

def line (v : ℂ) (r : ℝ) := height (S.rot*v) S.origin + S.scale*r

theorem top_eq (v : ℂ) (c : Continuous X) :
    top (S.rot*v) (S.curve X) = S.line v (top v X) := by
  obtain ⟨⟨x,h,j⟩,m⟩ := has_top v c
  obtain ⟨⟨y,k,l⟩,n⟩ := has_top (S.rot*v) (S.continuous c)
  refine le_antisymm ?_ ?_
  · rw [l,curve,projected,line]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (m y k) S.pos.le) _
  have z := n x h
  rw [curve,projected,← j] at z
  exact z

theorem bottom_eq (v : ℂ) (c : Continuous X) :
    bottom (S.rot*v) (S.curve X) = S.line v (bottom v X) := by
  obtain ⟨⟨x,h,j⟩,m⟩ := has_bottom v c
  obtain ⟨⟨y,k,l⟩,n⟩ := has_bottom (S.rot*v) (S.continuous c)
  refine le_antisymm ?_ ?_
  · have z := n x h
    rw [curve,projected,← j] at z
    exact z
  rw [l,curve,projected,line]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (m y k) S.pos.le) _

theorem gap_eq (v : ℂ) (c : Continuous X) (d : Continuous Y) :
    gap (S.rot*v) (S.curve X) (S.curve Y) = S.scale * gap v X Y := by
  rw [gap,top_eq _ _ c,bottom_eq _ _ d,line,line,gap]
  ring

theorem ratio (v : ℂ) (c : Continuous X) (d : Continuous Y) :
    gap (S.rot*v) (S.curve X) (S.curve Y) / Repeat.length (S.curve X) =
      gap v X Y / Repeat.length X := by
  rw [gap_eq S v c d,length,mul_div_mul_left _ _ S.pos.ne']

theorem window (h : Window v r B a X Y) :
    Window (S.rot*v) (S.line v r) B (S.scale*a) (S.curve X) (S.curve Y) := by
  refine ⟨S.unit_dir h.unit,S.embedded h.init,S.continuous h.last,?_,?_⟩
  · rw [top_eq S v h.init.reg.continuous,line,line]
    exact add_lt_add_right (mul_lt_mul_of_pos_left h.low S.pos) _
  rw [bottom_eq S v h.last,line,line,length]
  linarith [mul_lt_mul_of_pos_left h.high S.pos]

end Similarity
end Gap

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Gap.Similarity.window
#print axioms MigrationGeometry.Carrier.Gap.Similarity.ratio
