import SolitonClassification.Transverse.FrozenAngle

/-! # All hypotheses of the analytic sign theorem follow from the scalar section -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
open GlobalSupport FrozenStress

namespace LaunchData

variable {q : ℝ} {a : Phase} (d : LaunchData q a)

theorem angle_past {t : ℝ} (i : t ≤ 0) :
    0 < d.angle t ∧ d.angle t ≤ π/2 := by
  refine ⟨?_,?_⟩
  · have a : 0 < d.angle 0 := by
      rw [d.first_angle]
      exact arcsin_pos.mpr (d.signs le_rfl).2.2
    by_contra! l
    have c : Continuous d.angle :=
      continuous_iff_continuousAt.mpr fun x => (d.angle_d x).continuousAt
    obtain ⟨s,j,h⟩ := intermediate_value_Icc i c.continuousOn
      (show (0:ℝ) ∈ Icc (d.angle t) (d.angle 0) from ⟨l,a.le⟩)
    have w := (d.angle_frame s).1
    rw [h,sin_zero] at w
    exact (d.signs j.2).2.2.ne w.symm
  have k := rises (f:=d.angle) i (fun s j => ⟨_,d.angle_d s,(d.signs j.2).1.le⟩)
  rw [d.first_angle] at k
  exact k.trans (arcsin_le_pi_div_two _)

theorem angle_limit : Tendsto d.angle atBot (𝓝 0) := by
  have z := (continuous_arcsin.tendsto _).comp d.past_limits.2.2
  rw [arcsin_zero] at z
  apply z.congr'
  filter_upwards [eventually_le_atBot 0] with t i
  have h := d.angle_past i
  rw [Function.comp_apply,(d.angle_frame t).1,arcsin_sin (by linarith [pi_pos]) h.2]

def incoming : Incoming d.orbit where
  θ := d.angle
  dθ := d.angle_d
  fs s := (d.angle_frame s).1
  gc s := (d.angle_frame s).2
  angle := d.angle_limit
  curv := d.past_limits.1
  slope := d.past_limits.2.1
  germ := by
    filter_upwards [eventually_le_atBot 0] with t i
    exact ⟨(d.angle_past i).1,(d.signs i).1,by linarith only [(d.angle_past i).2,pi_pos]⟩

theorem negative : ∃ C : ℝ, C ≤ -1/100 ∧ Tendsto d.orbit.rawI atTop (𝓝 C) := by
  obtain ⟨C,p,w,_⟩ := d.incoming.signed_limit
  exact ⟨C,p,w⟩

end LaunchData

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.LaunchData.negative
