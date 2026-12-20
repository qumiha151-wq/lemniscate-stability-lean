import SolitonClassification.Transverse.ImpactIdentity

/-! # Matching every convergent sequence of turn states to the corresponding frozen impact -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

open GlobalSupport FrozenStress

namespace Series

variable {L q c : ℝ} (f : Series L q c)

variable {a : Phase} (g : Tendsto (fun n => (f.p n).innerState 0) atTop (𝓝 a))
include g

theorem amp_positive {x : ℝ} (j : 0 ≤ x) : 0 < innerAmp (solution 0 a x) := by
  have d := (f.p 0).z.passage.width
  apply lt_of_lt_of_le (d.pos.trans_le d.bound)
  apply ge_of_tendsto ((innerAmp_c.tendsto _).comp (f.inner_limit g x))
  filter_upwards [(f.slow_inner x).eventually (gt_mem_nhds right_pos)] with n h
  have p := (f.p n).z.pos
  have u := (f.p n).clear _ (show (f.p n).innerTime x ∈ Icc 0 rightTime from
    ⟨div_nonneg j (by positivity),h.le⟩)
  rw [Function.comp_apply,Trip.inner_amp,mul_comm]
  exact ((div_lt_iff₀ (by positivity : 0 < (f.p n).z.R^4)).mp u).le

theorem impact_limit {x : ℝ} (j : 0 ≤ x) :
    Tendsto (fun n => (f.p n).scaledCross ((f.p n).innerTime x))
      atTop (𝓝 ((f.launches g).orbit.rawI x/√2)) := by
  have z := f.amp_positive g j
  have y := (impact_c z).tendsto.comp (f.inner_limit g x)
  have e : impact (solution 0 a x) = (f.launches g).orbit.rawI x/√2 := by
    let u := (f.launches g).orbit
    have i : 0 < u.amplitude x := z
    change u.transverse x/√(2*u.amplitude x) = u.rawI x/√2
    rw [Real.sqrt_mul (by norm_num),Orbit.rawI,Orbit.root,Orbit.across]
    field_simp
    rw [Real.sq_sqrt i.le]
  rw [e] at y
  exact y.congr fun n => ((f.p n).scaled_impact x).symm

theorem matching_limit {C : ℝ} (h : Tendsto (f.launches g).orbit.rawI atTop (𝓝 C)) :
    Tendsto (fun n => (f.p n).offset) atTop (𝓝 (C/√2)) :=
  f.offset_limit (fun _ i => f.impact_limit g i) (h.div_const _)

end Series

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Series.impact_limit
#print axioms ClosedSimilarity.Limits.Ray.Series.matching_limit
