import SolitonClassification.Limits.ParameterSize

/-! # Transfer a neighborhood of analytic parameters to every sufficiently large profile -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

namespace Family
variable {q : ℝ} (f : Family q)

theorem transfer {P : ℝ → Prop} (i : ∀ᶠ e in 𝓝 0, P e) :
    ∃ R, ∀ p : Profile, R≤p.H → f.Models p → ∀ t, Returns p t →
      ∃ e, 0<e ∧ P e ∧ f.Domain e ∧ f.angleAt e=t := by
  obtain ⟨δ,d,k⟩ := Metric.eventually_nhds_iff.mp i
  obtain ⟨R,l⟩ := small_parameter d
  refine ⟨R,fun p h b t w => ?_⟩
  obtain ⟨g,e,v,a⟩ := b
  have j : e=parameter g := a.param
  have z : 0<e := v.1.small
  have u : e<δ := j.trans_lt (l p h ((returns_iff p).mp ⟨_,w⟩) g)
  exact ⟨e,z,k (by rw [Real.dist_eq,sub_zero,abs_of_pos z];exact u),v,(a.returns w).symm⟩

theorem small {δ : ℝ} (d : 0<δ) :
    ∃ R, ∀ p : Profile, R≤p.H → f.Models p → ∀ t, Returns p t → |t|<δ := by
  have j : Tendsto f.angleAt (𝓝 0) (𝓝 0) := by
    have m : ContinuousAt f.angleAt 0 := (angle_analytic f.analytic_wave).continuousAt
    simpa only [ContinuousAt,angleAt,angle,zero_mul] using m
  obtain ⟨R,b⟩ := f.transfer (Metric.tendsto_nhds.mp j δ d)
  refine ⟨R,fun p h i t k => ?_⟩
  obtain ⟨e,_,m,_,rfl⟩ := b p h i t k
  simpa only [Real.dist_eq,sub_zero] using m

end Family

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.Family.transfer
#print axioms ClosedSimilarity.Limits.Branch.Family.small
