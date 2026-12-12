import LengthGrowth.ActualFlow.EdgeLift
import LengthGrowth.ActualFlow.EdgeDomain
import LengthGrowth.ActualFlow.EdgeCoercive
import LengthGrowth.ActualFlow.RowsFrequencies

/-! The simple two-mode correction and the endpoint-independent energy
estimate give the even resolvent on every admissible line. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Edge
set_option maxHeartbeats 750000

theorem even_estimate {z : ℂ} (hz : -(1/4) ≤ z.re) (d : E) :
    ‖d‖ ≤ 60 * ‖op z d‖ :=
  jet_coercive hz d.val d.property.1 (.inr d.property.2)

theorem even_inverse {z : ℂ} (hz : -(1/4) ≤ z.re) :
    ∃ S : H →L[ℂ] E, (∀ f, op z (S f) = f) ∧ (∀ d, S (op z d) = d) ∧ ‖S‖ ≤ 60 := by
  have hs : Function.Surjective (op z) := by
    intro f
    obtain ⟨d,hd,hf,hp,hr⟩ := free_odd_traces hz f 0 0
    exact ⟨⟨d,hd,hp,hr⟩,hf⟩
  have ha := (op z).antilipschitz_of_bound (K := 60) (by simpa using even_estimate hz)
  let e := ContinuousLinearEquiv.ofBijective (op z) (LinearMap.ker_eq_bot.mpr ha.injective)
    (LinearMap.range_eq_top.mpr hs)
  have he (f : H) : op z (e.symm f) = f := e.apply_symm_apply f
  refine ⟨e.symm.toContinuousLinearMap,he,e.symm_apply_apply,?_⟩
  apply e.symm.toContinuousLinearMap.opNorm_le_bound (by norm_num)
  intro f
  exact (even_estimate hz (e.symm f)).trans_eq (by rw [he])

theorem even_line (η : ℝ) (hη : η ≤ 1/4) :
    ∃ S : ℝ → H →L[ℂ] E, Continuous S ∧ (∀ ξ, ‖S ξ‖ ≤ 60) ∧
      ∀ ξ f, op (freq η ξ) (S ξ f) = f := by
  have hz (ξ : ℝ) : -(1/4) ≤ (freq η ξ).re := by rw [freq_re]; linarith
  choose S hs _ hb using fun ξ => even_inverse (hz ξ)
  have diff (x y : ℝ) : ‖S x - S y‖ ≤ 3600 * ‖freq η y - freq η x‖ := by
    apply (S x - S y).opNorm_le_bound (by positivity)
    intro f
    have he : op (freq η x) (S x f - S y f) =
        (freq η y - freq η x) • (S y f).val 0 := by
      rw [map_sub,hs]
      calc
        _ = op (freq η y) (S y f) - op (freq η x) (S y f) := by rw [hs]
        _ = _ := by
          change freq η y • (S y f).val 0 - evenA (S y f) -
            (freq η x • (S y f).val 0 - evenA (S y f)) = _
          rw [sub_smul]
          abel
    have hy : ‖(S y f).val 0‖ ≤ 60 * ‖f‖ :=
      (coord_bound _ _).trans (((S y).le_opNorm f).trans
        (mul_le_mul_of_nonneg_right (hb y) (norm_nonneg _)))
    refine (even_estimate (hz x) (S x f - S y f)).trans ?_
    rw [he,norm_smul]
    calc
      _ ≤ 60 * (‖freq η y - freq η x‖ * (60 * ‖f‖)) := by gcongr
      _ = _ := by ring
  refine ⟨S,continuous_iff_continuousAt.mpr fun x => ?_,hb,hs⟩
  have h : Continuous (fun y => (3600:ℝ) * ‖freq η x - freq η y‖) :=
    continuous_const.mul ((continuous_const.sub (freq_continuous η)).norm)
  change Tendsto S (𝓝 x) (𝓝 (S x))
  refine (tendsto_iff_norm_sub_tendsto_zero (f := S) (b := S x)).mpr ?_
  refine squeeze_zero (fun y => norm_nonneg (S y - S x)) (fun y => diff y x) ?_
  simpa using h.tendsto x

end LengthGrowth.RotatingFront.Rows.Edge

#print axioms LengthGrowth.RotatingFront.Rows.Edge.even_line
