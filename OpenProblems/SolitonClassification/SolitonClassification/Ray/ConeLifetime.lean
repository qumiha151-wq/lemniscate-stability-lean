import SolitonClassification.Ray.SeedCone

/-! # A growing trajectory keeps its orientation and must exit in bounded time -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
namespace Strip

variable {x : Shot} {L R q : ℝ} (h : Strip x L R q)

include h

theorem orientation {σ : ℝ} (o : 0 < σ*(x.jet L).u) (p : 0 < (x.jet L).P) :
    0 < σ*(x.jet R).u := by
  by_contra! j
  have c : ContinuousOn (fun r => σ*(x.jet r).u) (Icc L R) := by
    intro r hr
    have s := x.motion (by linarith [h.start,hr.1] : 0 < r)
    exact (s.du.const_mul σ).continuousAt.continuousWithinAt
  obtain ⟨r,i,d⟩ := intermediate_value_Icc' h.order c ⟨j,o.le⟩
  have v : (x.jet r).u = 0 := (mul_eq_zero.mp d).resolve_left (left_ne_zero_of_mul o.ne')
  have w := (h.restrict i).backward (left_mem_Icc.mpr i.1)
  have a : (x.jet r).P ≤ 0 := by
    unfold Jet.P Jet.A
    rw [v]
    linarith only [(x.jet r).Z0]
  exact p.not_ge (w.trans (mul_nonpos_of_nonpos_of_nonneg a (sq_nonneg _)))

theorem lifetime {p : ℝ} (u : 0 < p) (v : p ≤ (x.jet L).P) :
    R ≤ 9*q^2*L^4/p := by
  have o := h.order
  have l : 0 ≤ L := by linarith [h.start]
  have r : 1 ≤ R := by linarith [h.start]
  have m := (x.jet R).PE.trans ((x.jet R).EW.trans (h.bound (right_mem_Icc.mpr o)))
  have b := (v.trans (h.backward (left_mem_Icc.mpr o))).trans
    (mul_le_mul_of_nonneg_right m (sq_nonneg _))
  have d : R*fade L R^2 ≤ L^4 := by
    have g : R ≤ R^4 := by simpa using
      (pow_le_pow_right₀ r (by decide : (1:ℕ) ≤ 4))
    have w : fade L R^2 ≤ fade L R := by
      simpa [sq] using mul_le_mul_of_nonneg_left (fade_le l o) (fade_pos L R).le
    exact (mul_le_mul g w (sq_nonneg _) (by positivity)).trans (fade_power h.start o)
  apply (le_div_iff₀ u).mpr
  linarith only [mul_le_mul_of_nonneg_left b (zero_le_one.trans r),
    mul_le_mul_of_nonneg_left d (sq_nonneg q)]

end Strip

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Strip.orientation
#print axioms ClosedSimilarity.Limits.Ray.Strip.lifetime
