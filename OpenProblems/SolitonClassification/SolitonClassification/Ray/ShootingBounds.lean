import SolitonClassification.Ray.ReturnBracket

/-! # Simultaneous estimates on a fixed returning interval -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

def lowerMass := mass leftTime/2
def upperMass := 2*mass rightTime

theorem left_mass : 0 < mass leftTime :=
  mass_pos ⟨left_pos,(left_right.trans right_end).le⟩

theorem mass_order : mass leftTime < mass rightTime :=
  mass_strict ⟨left_pos.le,(left_right.trans right_end).le⟩
    ⟨(left_pos.trans left_right).le,right_end.le⟩ left_right

theorem lower_pos : 0 < lowerMass := div_pos left_mass (by norm_num)
theorem right_pos : 0 < rightTime := left_pos.trans left_right

namespace Run

structure Ready {L q c : ℝ} (z : Run L q c) (δ : ℝ) : Prop where
  safe : z.Safe rightTime
  exactPhase : z.Clear rightTime
  angle : ∀ t ∈ Icc leftTime rightTime, |z.heading t - z.β - π| < δ
  clock : ∀ t ∈ Icc leftTime rightTime, z.phaseScale t ∈ Ioo lowerMass upperMass
  left : 0 < (z.motion.Y leftTime).re
  right : (z.motion.Y rightTime).re < 0

theorem ready_after (L q : ℝ) {c δ : ℝ} (p : 0 < c) (j : 0 < δ) :
    ∃ H : ℝ, ∀ z : Run L q c, H ≤ z.R → z.Ready δ := by
  obtain ⟨A,g⟩ := eventually_safe L q p right_end
  obtain ⟨B,y⟩ := clear_long L q (c := c) right_end
  obtain ⟨C,e⟩ := uniform_angle L q c left_pos right_end j
  obtain ⟨D,m⟩ := phase_limit L q c right_pos right_end lower_pos
  obtain ⟨E,r⟩ := position_faces L q c
  refine ⟨max (max A B) (max C (max D E)),?_⟩
  intro z h
  simp only [max_le_iff] at h
  obtain ⟨⟨a,b⟩,u,v,w⟩ := h
  exact ⟨g z a,y z b,e z u,by
    intro t i
    have k := abs_lt.mp (m z v t ⟨left_pos.le.trans i.1,i.2⟩)
    have l : Set.Icc leftTime rightTime ⊆ Set.Icc 0 endTime := Icc_subset_Icc left_pos.le right_end.le
    have f := mass_strict.monotoneOn (l (left_mem_Icc.mpr left_right.le)) (l i) i.1
    have n := mass_strict.monotoneOn (l i) (l (right_mem_Icc.mpr left_right.le)) i.2
    unfold lowerMass at k
    unfold lowerMass upperMass
    constructor <;> linarith only [f,n,k.1,k.2,left_mass,mass_order],
    (r z w).1,(r z w).2⟩

end Run

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Run.ready_after
