import Migration.VariationJets

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
variable {H : ℝ} {n : ℕ} {F G : Family}
set_option maxHeartbeats 900000

theorem Regular.slice_smooth (p : Regular H F) {t : ℝ} (ht : t ∈ Icc 0 H) :
    ContDiff ℝ ∞ (fun z => F z t) := by
  obtain ⟨W, sm, rep⟩ := p
  let E : TimePath H →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ ⟨t,ht⟩
  rw [show (fun z => F z t) = E ∘ W from funext fun z => (rep z ⟨t,ht⟩).symm]
  exact E.contDiff.comp sm

private theorem partial_value {W : Plane → TimePath H} (sm : ContDiff ℝ ∞ W)
    (rep : ∀ (z : Plane) (t : Icc (0:ℝ) H), W z t = F z t)
    (v z : Plane) (t : Icc (0:ℝ) H) :
    fderiv ℝ W z v t = partialAlong v F z t := by
  let E : TimePath H →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ t
  unfold partialAlong
  rw [show (fun a => F a t) = E ∘ W from funext fun a => (rep a t).symm,
    (E.hasFDerivAt.comp z (sm.differentiable (by simp) z).hasFDerivAt).fderiv]
  rfl

theorem Regular.partialAlong (p : Regular H F) (v : Plane) : Regular H (partialAlong v F) := by
  obtain ⟨W, sm, rep⟩ := p
  have ds : ContDiff ℝ ∞ (fderiv ℝ W) := sm.fderiv_right (by simp)
  exact ⟨fun z => fderiv ℝ W z v, ds.clm_apply contDiff_const, partial_value sm rep v⟩

/-- The bounded time primitive evaluated at b. -/
private def primitiveAt (hH : 0 ≤ H) (b : ℝ) : TimePath H →L[ℝ] ℝ := by
  let L : TimePath H →ₗ[ℝ] ℝ := {
    toFun w := ∫ s in (0:ℝ)..b, IccExtend hH w s
    map_add' := by
      intro w y
      exact intervalIntegral.integral_add
        ((continuous_IccExtend_iff.mpr w.continuous).intervalIntegrable ..)
        ((continuous_IccExtend_iff.mpr y.continuous).intervalIntegrable ..)
    map_smul' := by
      intro c w
      exact intervalIntegral.integral_const_mul c (IccExtend hH w) }
  apply L.mkContinuous |b|
  intro w
  change ‖∫ s in (0:ℝ)..b, IccExtend hH w s‖ ≤ _
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C:=‖w‖)
    (fun _ _ => w.norm_coe_le_norm _)).trans
  rw [sub_zero, mul_comm]

private theorem slice_identity (p : Regular H F) (r : Rate H F G) {W : Plane → TimePath H}
    (rep : ∀ (z : Plane) (t : Icc (0:ℝ) H), W z t = G z t)
    (hH : 0 ≤ H) {b : ℝ} (hb : b ∈ Icc 0 H) :
    (fun a => F a b - F a 0) = primitiveAt hH b ∘ W := by
  funext a
  change F a b - F a 0 = ∫ s in (0:ℝ)..b, IccExtend hH (W a) s
  have c : Continuous (IccExtend hH (W a)) := continuous_IccExtend_iff.mpr (W a).continuous
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb.1
    ((p.continuous_time a).mono (Icc_subset_Icc_right hb.2)) _ (c.intervalIntegrable ..)
  intro s hs
  have ht : s ∈ Ioo 0 H := ⟨hs.1, hs.2.trans_le hb.2⟩
  rw [IccExtend_of_mem _ _ (Ioo_subset_Icc_self ht), rep]
  exact r a s ht

/-- Differentiate the primitive identity in the parameter norm and use
the fundamental theorem of calculus at each interior time. -/
theorem Rate.partialAlong (r : Rate H F G) (p : Regular H F) (q : Regular H G) (v : Plane) :
    Rate H (partialAlong v F) (partialAlong v G) := by
  obtain ⟨W, sm, rep⟩ := q
  intro z t ht
  have hH : 0 ≤ H := ht.1.le.trans ht.2.le
  let w := fderiv ℝ W z v
  have iden (b : ℝ) (hb : b ∈ Icc 0 H) :
      Parametric.partialAlong v F z b = (∫ s in (0:ℝ)..b, IccExtend hH w s) +
        Parametric.partialAlong v F z 0 := by
    have db := ((p.slice_smooth hb).differentiable (by simp) z).hasFDerivAt
    have d0 := ((p.slice_smooth (left_mem_Icc.mpr hH)).differentiable (by simp) z).hasFDerivAt
    have dl := (primitiveAt hH b).hasFDerivAt.comp z (sm.differentiable (by simp) z).hasFDerivAt
    rw [← slice_identity p r rep hH hb] at dl
    apply sub_eq_iff_eq_add.mp
    exact congrArg (fun L : Plane →L[ℝ] ℝ => L v) ((db.sub d0).unique dl)
  have cw : Continuous (IccExtend hH w) := continuous_IccExtend_iff.mpr w.continuous
  have d := (cw.integral_hasStrictDerivAt 0 t).hasDerivAt.add_const (Parametric.partialAlong v F z 0)
  rw [IccExtend_of_mem _ _ (Ioo_subset_Icc_self ht), show w = fderiv ℝ W z v from rfl,
    partial_value sm rep] at d
  apply d.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with b hb
  exact iden b (Ioo_subset_Icc_self hb)

theorem Jets.partialAlong (p : Jets H n F) (v : Plane) : Jets H n (partialAlong v F) := by
  induction n generalizing F with
  | zero => exact p.regular.partialAlong v
  | succ n ih =>
    obtain ⟨s, G, r, q⟩ := p
    exact ⟨s.partialAlong v, Parametric.partialAlong v G, r.partialAlong s q.regular v, ih q⟩

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Jets.partialAlong
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Regular.slice_smooth

