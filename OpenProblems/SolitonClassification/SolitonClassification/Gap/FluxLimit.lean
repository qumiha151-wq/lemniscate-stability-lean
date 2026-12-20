import SolitonClassification.Gap.FluxChange

/-! # Pass to a limiting circle without a lower bound on the relative stress. -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
open Branch
namespace Selected
open SlowStress
namespace Gap

variable {ι : Type*} {l : Filter ι}
    {a b p f q r x y j : ι → ℝ} {z : ι → ℂ} {X Y Q R k : ℝ} {Z : ℂ}

theorem action_limit (d : Cubic) (w : k≠0)
    (u : Y=k*Q) (v : R*Q=0) (g : X^2+Y^2+3*γ*R^2=k^2)
    (e : R=0 → Z=coord X Y^2)
    (A : Tendsto a l (𝓝 (Q*X))) (B : Tendsto b l (𝓝 (Q*Y)))
    (P : Tendsto p l (𝓝 (driftX k (Q*Y)))) (F : Tendsto f l (𝓝 (driftY (Q*X))))
    (c : Tendsto q l (𝓝 Q)) (h : Tendsto r l (𝓝 R)) (o : Tendsto j l (𝓝 k))
    (m : Tendsto x l (𝓝 X)) (n : Tendsto y l (𝓝 Y)) (i : Tendsto z l (𝓝 Z)) :
    Tendsto (fun t => normalizedFlux d (q t) (j t) (r t) (x t) (y t) (z t)-
      action d k (a t) (b t) (p t) (f t)) l (𝓝 (-defect d k)) := by
  have U : Tendsto (fun t => action d k (a t) (b t) (p t) (f t)) l
      (𝓝 (action d k (Q*X) (Q*Y) (driftX k (Q*Y)) (driftY (Q*X)))) := by
    have s : Continuous (fun a : ℝ × ℝ × ℝ × ℝ => action d k a.1 a.2.1 a.2.2.1 a.2.2.2) := by
      unfold action dFourthR dFourthI poly poly'
      fun_prop
    simpa only [Function.comp_def] using! (s.tendsto _).comp (A.prodMk_nhds (B.prodMk_nhds (P.prodMk_nhds F)))
  have V : Tendsto (fun t => normalizedFlux d (q t) (j t) (r t) (x t) (y t) (z t)) l
      (𝓝 (normalizedFlux d Q k R X Y Z)) := by
    have wk : (k:ℂ)≠0 := by exact_mod_cast w
    have s : Continuous (fun t : ℝ × ℝ × ℝ => source d t.1 t.2.1 t.2.2) := by
      unfold source
      fun_prop
    have a₁ := (s.tendsto _).comp (h.prodMk_nhds (m.prodMk_nhds n))
    simpa only [Function.comp_def,Pi.div_apply,starRingEnd_apply] using! ((c.ofReal.pow 3).div o.ofReal wk).mul (((continuous_star.tendsto _).comp i).mul a₁)
  simpa only [normalized_identity d w u v g e,sub_right_comm _ (defect d k),sub_self,zero_sub]
    using V.sub U

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.action_limit
