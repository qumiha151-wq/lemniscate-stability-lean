import SolitonClassification.Ray.ParameterRectangle

/-! # The resulting run and its terminal observations on the successful slice -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
namespace Rect

variable {L a m q c δ H : ℝ} {n : ℕ} (r : Rect L a m q c δ H n)

theorem near (t : r.domain) : Near (family (t.val 0) (t.val 1)) (L^3) m := by
  obtain ⟨k,d,_⟩ := r.inside t t.property.1
  exact r.d.bench.launch.box _ _ k d

theorem late (t : r.domain) : H ≤ t.val 2 := (r.inside _ t.property.1).2.2.1

theorem time (t : r.domain) : t.val 3 ∈ Icc leftTime rightTime :=
  (r.inside _ t.property.1).2.2.2

def run (t : r.domain) : Run L q c :=
  ⟨family (t.val 0) (t.val 1),t.val 2,
    r.d.turn _ (r.late t) _ (r.near t) t.property.2,
    r.d.bench.small_angle (r.near t) t.property.2.toStrip⟩

theorem ready (t : r.domain) : (r.run t).Ready δ :=
  r.d.ready _ (r.late t)

theorem vary : Varying r.run := by
  have f (i : Fin 4) : Continuous (fun t : r.domain => t.val i) :=
    (continuous_apply i).comp continuous_subtype_val
  refine ⟨f 2,?_,?_,?_⟩
  · simpa only [run,initial_k] using f 0
  · simpa only [run,initial_F] using f 1
  · intro t; simp only [run,initial_k,initial_F]

theorem sign (t : r.domain) {σ : ℝ} (s : σ^2 = 1) (f : σ*t.val 1 = a/1000) :
    σ*(r.run t).β < -δ := by
  apply r.d.signed (r.run t) (r.late t) (r.near t) σ s
  simpa only [run,initial_F] using f

def test (t : r.domain) : Controls :=
  ![0,π - (r.run t).heading (t.val 3),
    (r.run t).phase (t.val 3) - crest - n*cycle,
    -((r.run t).motion.Y (t.val 3)).re]

theorem test_c (i : Fin 4) : Continuous (fun t => r.test t i) := by
  have k : Continuous (fun t : r.domain => t.val 3) :=
    (continuous_apply _).comp continuous_subtype_val
  have v := r.vary
  fin_cases i
  · exact continuous_const
  · exact continuous_const.sub (v.heading k (fun t =>
      ((r.ready t).safe _ ⟨left_pos.le.trans (r.time t).1,(r.time t).2⟩).1))
  · exact ((v.phase k).sub continuous_const).sub continuous_const
  · exact (v.position k).neg

end Rect

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Rect.vary
#print axioms ClosedSimilarity.Limits.Ray.Rect.test_c
