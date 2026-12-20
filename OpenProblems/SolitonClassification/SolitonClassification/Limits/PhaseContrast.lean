import SolitonClassification.Limits.PhaseLapse

/-! # The rapid correction stays small after dividing by the full separation -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

namespace Response
open Phased

variable {ι : Type} {l : Filter ι}

theorem inverse_limit {f g c : ι → ℝ} {b : ℝ} (i : Tendsto f l (𝓝 1))
    (j : Tendsto g l (𝓝 1)) (k : Tendsto (fun n => c n*(f n-g n)) l (𝓝 b)) :
    Tendsto (fun n => c n*((f n)⁻¹-(g n)⁻¹)) l (𝓝 (-b)) := by
  have t := k.neg.div (i.mul j) (by norm_num)
  rw [one_mul,div_one] at t
  refine t.congr' ?_
  filter_upwards [i.eventually_ne one_ne_zero,j.eventually_ne one_ne_zero] with n s u
  rw [Pi.div_apply]
  field_simp;ring

variable {f g : ι → State} {e c : ι → ℝ} {q : ℝ} {z : State}
    (d : Tendsto e l (𝓝 0))
    (i : Tendsto f l (𝓝 (circle q))) (j : Tendsto g l (𝓝 (circle q)))
    (k : Tendsto (fun n => c n • (f n-g n)) l (𝓝 z))

include k in
theorem weight_gap :
    Tendsto (fun n => c n*(Phased.W (f n)-Phased.W (g n))) l (𝓝 (Phased.W z)) :=
  (continuous_snd.snd.fst.tendsto z).comp k

include d i j k

theorem denominator_gap (θ : ι → ℝ) :
    Tendsto (fun n => c n*(denominator (e n) (θ n) (f n)-denominator (e n) (θ n) (g n)))
      l (𝓝 (Phased.W z)) := by
  have v := Averaging.scaled ((wave_smooth (z:=circle q) zero_lt_one).hasStrictFDerivAt
    (by norm_num)) i j k
  have h := (weight_gap k).add (Averaging.shifted_sample d v θ)
  rw [add_zero] at h
  exact h.congr fun n => by
    rw [denominator,denominator,at_scale,at_sub];ring

theorem state_gap (θ : ι → ℝ) :
    Tendsto (fun n => c n • (localState (e n) (θ n) (f n)-localState (e n) (θ n) (g n)))
      l (𝓝 (tangent q z)) := by
  have v := Averaging.scaled ((coord_smooth (z:=circle q) zero_lt_one).hasStrictFDerivAt
    (by norm_num)) i j k
  rw [coord_d] at v
  have u := inverse_limit (denominator_limit d i θ) (denominator_limit d j θ)
    (denominator_gap d i j k θ)
  exact v.prodMk_nhds ((weight_gap k).prodMk_nhds u)

end Response

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Response.inverse_limit
#print axioms ClosedSimilarity.Limits.Selected.Response.weight_gap
#print axioms ClosedSimilarity.Limits.Selected.Response.denominator_gap
#print axioms ClosedSimilarity.Limits.Selected.Response.state_gap
