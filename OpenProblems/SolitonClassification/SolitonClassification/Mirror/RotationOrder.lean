import SolitonClassification.Mirror.RotationGenerated

/-! # Order of the image rotation group of every primitive nonzero-winding profile -/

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

namespace IndexOf
variable {p : Profile} {L : ℝ} {d : ℕ} (h : IndexOf p L d)
include h

theorem no_collision (v : First p) {m n : ℕ} (i : m<n) (j : n<d) :
    power p L m≠power p L n := by
  intro e
  have a := h.least.1.1
  have k : Function.Periodic p.X ((n:ℝ)*L-m*L) := by
    intro t
    have r := h.advance n (t-m*L)
    rw [←e,←h.advance,sub_add_cancel] at r
    rw [←r,show t+((n:ℝ)*L-m*L)=t-m*L+n*L by ring]
  have w : (m:ℝ)*L<n*L := mul_lt_mul_of_pos_right (by exact_mod_cast i) a
  have y := v _ (sub_pos.mpr w) k
  rw [h.total] at y
  exact (mul_lt_mul_of_pos_right (by exact_mod_cast j : (n:ℝ)<d) a).not_ge
    (y.trans (sub_le_self _ (by positivity)))

theorem distinct (v : First p) : InjOn (power p L) (Iio d) := by
  intro x b y c e
  rcases lt_trichotomy x y with i|i|i
  · exact (h.no_collision v i c e).elim
  · exact i
  exact (h.no_collision v i b e.symm).elim

theorem order (v : First p) (e : p.rotation≠0) : (rotations p).ncard=d := by
  rw [h.generates e,(h.distinct v).ncard_image,←Finset.coe_range,
    ncard_coe_finset,Finset.card_range]

end IndexOf

theorem rotation_group {p : Profile} (v : First p) (e : p.rotation≠0) :
    ∃ L, IsLeast (Times p) L ∧ 0<(rotations p).ncard ∧
      p.c.period=(rotations p).ncard*L := by
  obtain ⟨L,d,h⟩ := index_exists p
  rw [h.order v e]
  exact ⟨L,h.least,h.pos,h.total⟩

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.IndexOf.order
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.rotation_group
