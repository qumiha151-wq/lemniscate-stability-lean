import SolitonClassification.Transverse.InnerWindow

/-! # Unit frozen forcing and a positive prescribed scalar section at the turn -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

open GlobalSupport

structure LaunchData (q : ℝ) (a : Phase) : Prop where
  section_eq : a 0+a 1-a 2=q
  positive : 0 < q
  unit : a 2^2+a 3^2=1
  past : ∀ t ≤ 0, Tiny (solution 0 a t)

namespace Trip

variable {L q c : ℝ} (p : Trip L q c)

theorem radial_data :
    p.innerState 0 2^2+p.innerState 0 3^2 = ‖p.flow.Y 0‖^2 := by
  rw [p.frameY,norm_mul,p.flow.unit,mul_one,← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  simp [Complex.mul_im,Complex.mul_re]
  simp [innerState,support,markTime,innerTime,flow,Run.motion]
  ring

end Trip

namespace Series

variable {L q c : ℝ} (f : Series L q c)

theorem start_norm : Tendsto (fun n => ‖(f.p n).flow.Y 0‖) atTop (𝓝 1) := by
  have d := f.radius_cubed.const_div_atTop (trackCost L)
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) d
  have b := (abs_norm_sub_norm_le _ _).trans (f.p n).z.baseY
  rw [unit_norm] at b
  exact Real.dist_eq .. ▸ b

theorem launches {a : Phase} (g : Tendsto (fun n => (f.p n).innerState 0) atTop (𝓝 a)) :
    LaunchData q a := by
  have w := tendsto_pi_nhds.mp g
  refine ⟨?_,(f.p 0).z.passage.mark.positive,?_,fun t i =>
    tiny_closed (f.inner_limit g t) (f.past_bound i)⟩
  · apply tendsto_nhds_unique (((w 0).add (w 1)).sub (w 2))
    exact tendsto_const_nhds.congr (fun n => (f.p n).first_sum.symm)
  · have h := f.start_norm.pow 2
    rw [one_pow] at h
    apply tendsto_nhds_unique (((w 2).pow 2).add ((w 3).pow 2))
    exact h.congr (fun n => (f.p n).radial_data.symm)

end Series

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Series.launches
