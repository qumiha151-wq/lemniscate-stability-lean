import SolitonClassification.Transverse.InnerBounds

/-! # The whole past of every limiting trajectory stays in a small neighborhood of the ray -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
open GlobalSupport

namespace Trip

variable {L q c : ℝ} (p : Trip L q c)

theorem tiny_at {t : ℝ} (s : p.markTime t ∈ Icc (L^3) (p.z.R^3))
    (l : 3*p.z.R^3/4 ≤ p.markTime t) : Tiny (p.innerState t) := by
  have b := p.z.passage.mark
  obtain ⟨r,k,j⟩ := cube_cover b.order s
  have y : 0 < r := by linarith only [b.start,k.1]
  have v := p.z.pos
  obtain ⟨a,u,w,d⟩ := Jet.small_parts (b.within r k)
  rw [innerState,← j]
  simp only [Shot.jet] at a u w d
  refine ⟨?_,?_,?_,?_⟩
  · change |p.z.x.k (r^3)/p.z.R| ≤ _
    simpa only [pow_one] using (scale_order y k.2 1 (by simpa using a :
      |p.z.x.k (r^3)/r^1| ≤ 1/1000))
  · exact scale_order y k.2 2 u
  · change |-p.z.x.F (r^3)/p.z.R^3| ≤ _
    rw [neg_div,abs_neg]
    exact scale_order y k.2 3 w
  change p.z.x.G (r^3)/p.z.R^3 ∈ Icc (1/2) 2
  have e := abs_le.mp d
  have f := pow_pos y 3
  have r3 := pow_pos v 3
  rw [← j] at l
  constructor
  · rw [le_div_iff₀ r3]
    linarith only [(le_div_iff₀ f).mp (le_sub_iff_add_le.mp e.1),l,pow_pos v 3]
  · rw [div_le_iff₀ r3]
    linarith only [(div_le_iff₀ f).mp (sub_le_iff_le_add.mp e.2),pow_le_pow_left₀ y.le k.2 3,r3]

theorem first_tiny : Tiny (p.innerState 0) := by
  have z : p.markTime 0 = p.z.R^3 := by simp [p.markTime_eq]
  have m := p.z.passage.mark
  apply p.tiny_at
  · rw [z]
    exact right_mem_Icc.mpr (pow_le_pow_left₀ (by linarith [m.start]) m.order _)
  rw [z]
  linarith only [pow_pos p.z.pos 3]

theorem first_sum :
    p.innerState 0 0 + p.innerState 0 1 - p.innerState 0 2 = q := by
  simpa [innerState,p.markTime_eq,Jet.u,Shot.jet,neg_div]
    using p.z.passage.mark.tip

end Trip

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Trip.tiny_at
#print axioms ClosedSimilarity.Limits.Ray.Trip.first_sum
