import SolitonClassification.Ray.InitialLift

/-! # Continuation of the real stress angle through the transition and returning wave -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
namespace Run

variable {L q c : ℝ} (z : Run L q c)

def Safe (b : ℝ) := ∀ t ∈ Icc 0 b, 0 < z.motion.w t ∧ z.motion.e t ≠ unitDir z.β

theorem branch {b : ℝ} (safe : z.Safe b) (p : 0 ≤ b) :
    z.heading b - z.β ∈ Ioo 0 (2*π) := by
  have h : ContinuousOn (fun t => z.heading t - z.β) (Icc 0 b) :=
    (z.heading_c (K := Icc 0 b) (fun t i => (safe t i).1)).sub continuousOn_const
  have r (t) (i : t ∈ Icc 0 b) : spin (z.heading t - z.β) ≠ 1 := by
    intro e
    have a := spin_sub (z.heading t) z.β
    rw [e,one_mul,z.spin_heading (safe t i).1] at a
    exact (safe t i).2 a.symm
  constructor
  · by_contra! k
    obtain ⟨t,i,u⟩ := intermediate_value_Icc' p h ⟨k,z.initial.1.le⟩
    exact r t i (by rw [show z.heading t - z.β = 0 from u,spin_zero])
  · by_contra! k
    obtain ⟨t,i,u⟩ := intermediate_value_Icc p h ⟨z.initial.2.le,k⟩
    exact r t i (by rw [show z.heading t - z.β = 2*π from u];simpa using spin_full 1)

theorem safe_early {t : ℝ} (i : t ∈ Icc 0 (c/4)) :
    0 < z.motion.w t ∧ z.motion.e t ≠ unitDir z.β := by
  refine ⟨z.turn_pos i,?_⟩
  intro u
  have w := z.turn_gap i
  rw [u,sub_self,norm_zero] at w
  norm_num at w

theorem eventually_safe (L q : ℝ) {c b : ℝ} (p : 0 < c) (h : b < endTime) :
    ∃ H : ℝ, ∀ z : Run L q c, H ≤ z.R → z.Safe b := by
  have sub : Icc (c/4) b ⊆ Ioo 0 endTime :=
    fun _ t => ⟨lt_of_lt_of_le (by positivity) t.1,t.2.trans_lt h⟩
  obtain ⟨H,g⟩ := positive_limit isCompact_Icc sub L q c (by norm_num : (0:ℝ)<1)
  refine ⟨H,?_⟩
  intro y j t i
  rcases le_total t (c/4) with l | l
  · exact y.safe_early ⟨i.1,l⟩
  · obtain ⟨v,w⟩ := g y j t ⟨l,i.2⟩
    refine ⟨v,?_⟩
    intro e
    rw [e,← two_mul,norm_mul,unit_norm] at w
    norm_num at w

end Run

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Run.branch
#print axioms ClosedSimilarity.Limits.Ray.Run.eventually_safe
