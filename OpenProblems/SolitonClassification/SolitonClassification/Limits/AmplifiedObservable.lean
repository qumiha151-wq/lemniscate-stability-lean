import SolitonClassification.Limits.ComplexAverage

/-! # Strict differentiability gives convergence of all amplified slow contrasts -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

namespace Averaging
variable {ι : Type} {l : Filter ι} {θ : ι → ℝ → ℝ}

theorem scaled {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → G} {D : E →L[ℝ] G}
    {u v : ι → E} {k : ι → ℝ} {z d : E} (a : HasStrictFDerivAt f D z)
    (i : Tendsto u l (𝓝 z)) (j : Tendsto v l (𝓝 z))
    (b : Tendsto (fun n => k n • (u n-v n)) l (𝓝 d)) :
    Tendsto (fun n => k n • (f (u n)-f (v n))) l (𝓝 (D d)) := by
  have h := a.isLittleO.comp_tendsto (i.prodMk_nhds j)
  have e := ((Asymptotics.isBigO_refl k l).smul_isLittleO h).norm_right.tendsto_zero_of_tendsto
    b.norm
  simpa only [Function.comp_def,map_smul,←smul_add,sub_add_cancel,zero_add] using
    e.add ((D.continuous.tendsto d).comp b)

theorem differential {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → G}
    {u v : ι → E} {k : ι → ℝ} {z d : E} (a : ContDiffAt ℝ 1 f z)
    (i : Tendsto u l (𝓝 z)) (j : Tendsto v l (𝓝 z))
    (b : Tendsto (fun n => k n • (u n-v n)) l (𝓝 d)) :
    Tendsto (fun n => k n • (f (u n)-f (v n))) l (𝓝 (fderiv ℝ f z d)) :=
  scaled (a.hasStrictFDerivAt (by norm_num)) i j b

end Averaging

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Averaging.scaled
#print axioms ClosedSimilarity.Limits.Selected.Averaging.differential
