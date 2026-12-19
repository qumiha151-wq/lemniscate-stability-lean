import SolitonClassification.Limits.PhaseScale

/-! # Invert the fast phase on the whole real line -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Motion
variable (z : Motion) {t : ℝ}


structure Chart where
  time : ℝ ≃o ℝ
  live : ∀ t, 0<z.w t
  increasing : ∀ t, 0<z.speed t
  derivative : ∀ t, HasDerivAt time.symm (z.speed t) t
  position : ∀ x, z.m (time x)=M (z.phaseAt x)
  velocity : ∀ x, z.v (time x)=V (z.phaseAt x)

theorem chart_exists (p : ∀ t, 0<z.w t) {c : ℝ} (i : 0<c)
    (h : ∀ t, c≤z.speed t) : Nonempty z.Chart := by
  obtain ⟨g,d,m,v⟩ := z.global_phase p
  have a (s : ℝ) : HasDerivAt (fun t => (g t-crest)/z.rate) (z.speed s) s :=
    ((d s).sub_const _).div_const _
  obtain ⟨f,k⟩ := real_clock a i h
  have j : (⇑f)=(fun t => (g t-crest)/z.rate) := funext k
  have b (x : ℝ) : z.phaseAt x=g (f.symm x) := by
    have e := k (f.symm x)
    rw [f.apply_symm_apply] at e
    rw [phaseAt,e]
    rw [show f.symm ((g (f.symm x)-crest)/z.rate)=f.symm x by rw [←e],
      mul_div_cancel₀ _ z.rate_pos.ne',sub_add_cancel]
  refine ⟨f.symm,p,fun t => i.trans_le (h t),fun t => ?_,fun x => ?_,fun x => ?_⟩
  · change HasDerivAt (⇑f) _ _
    rw [j];exact a t
  · rw [b,m]
  rw [b,v]

namespace Chart
variable {z} (a : z.Chart)

theorem time_d (x : ℝ) : HasDerivAt a.time (z.speed (a.time x))⁻¹ x :=
  HasDerivAt.of_local_left_inverse a.time.continuous.continuousAt (a.derivative _)
    (a.increasing _).ne' (Eventually.of_forall a.time.symm_apply_apply)

end Chart

end Motion

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Motion.chart_exists
#print axioms ClosedSimilarity.Limits.Motion.Chart.time_d
