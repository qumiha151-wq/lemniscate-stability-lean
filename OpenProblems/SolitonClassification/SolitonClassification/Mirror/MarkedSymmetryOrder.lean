import SolitonClassification.Mirror.AnyTwoMarks

/-! # The odd and even rotation orders and the complete pair of marks -/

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

theorem arbitrary_mirrors {p : Profile} (f : First p) (v : p.rotation≠0) (m : HasMirror p) :
    p.b=0 ∧ p.a=1 ∧ ∃ s L, MirrorPoint p.X s ∧ IndexOf p L (rotations p).ncard ∧
      Ico s (s+L) ∩ {t | MirrorPoint p.X t}=({s,s+L/2}:Set ℝ) := by
  obtain ⟨u,s,y⟩ := (has_mirror v).mp m
  have e := (normal_iff _ _).mpr ⟨u,y⟩
  obtain ⟨L,d,h⟩ := index_exists p
  rw [h.order f v]
  exact ⟨u,(mirror_data e).2.1,s,L,e,h,h.marks e⟩

namespace Wind
variable {p : Journey} {σ : ℝ} {N M d : ℕ} (w : Wind σ N M d p)
include w

theorem nonzero : w.actual.rotation≠0 := by
  have i := w.winding
  rw [w.marked.rotation]
  rcases w.sign with rfl|rfl <;> exact mul_ne_zero
    (mul_ne_zero (by norm_num) (by positivity)) (by positivity)

theorem has_reflection : HasMirror w.actual := by
  apply (has_mirror w.nonzero).mpr
  have k : MirrorPoint w.actual.X 0 := by
    refine ⟨-1,by simp,fun x => ?_⟩
    rw [zero_add,zero_sub,w.marked.reflection,neg_one_mul]
  exact ⟨rfl,0,(mirror_data k).2.2⟩

theorem period_index (m : p.Primitive) : IndexOf w.actual p.length d := by
  refine ⟨⟨⟨p.length_pos,p.k_step⟩,fun t h => ?_⟩,w.copies,rfl⟩
  obtain ⟨_,i,u⟩ := m t h.1 h.2
  rw [u];exact le_mul_of_one_le_left p.length_pos.le (by exact_mod_cast i)

theorem rotation_count (m : p.Primitive) : (rotations w.actual).ncard=d :=
  (w.period_index m).order w.shortest w.nonzero

end Wind

theorem Packet.symmetries {σ a B δ ε : ℝ} {N M : ℕ} {p : Journey}
    (f : Packet σ a B δ ε N M p) :
    HasMirror f.wind.actual ∧ (rotations f.wind.actual).ncard=(if Even M then 2 else 1) :=
  ⟨f.wind.has_reflection,f.wind.rotation_count f.primitive⟩

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.arbitrary_mirrors
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Packet.symmetries
