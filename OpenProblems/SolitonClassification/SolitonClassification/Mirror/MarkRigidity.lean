import SolitonClassification.Mirror.MarkData

/-! # Exact agreement of the two shooting parameters implies equivalence of the unmarked images -/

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

namespace Origin
variable {p : Profile} {x : ℝ} (o : Origin p x)
include o

theorem identified {q : Profile} {y : ℝ} (u : Origin q y) {M : ℕ} (i : 0<M)
    (v : markRatio p x=markRatio q y) (z : markTime p x M=markTime q y M) :
    Equivalent p q := by
  have h : markLoad p x=markLoad q y := mul_left_cancel₀ (span_pos i).ne'
    ((div_eq_div_iff o.load_pos.ne' u.load_pos.ne').mp z).symm
  apply match_normal o.pure.1 u.pure.1 o.normal u.normal (show Sign 1 from .inl rfl)
  · rw [one_mul]
    apply (sq_eq_sq₀ u.crest.le o.crest.le).mp
    rw [o.load_eq_k,u.load_eq_k] at h
    linarith
  rw [o.normal_eq,u.normal_eq,one_mul,v,h]

theorem marked_data (g : p.slow.Chart) :
    (Profile.viewArc g).x x=0 ∧ (Profile.viewArc g).y x= -D*markRatio p x := by
  rw [Profile.view_x,Profile.view_y,o.along,zero_div,markRatio]
  refine ⟨rfl,?_⟩
  have := D_pos
  field_simp

end Origin

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Origin.identified
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Origin.marked_data
