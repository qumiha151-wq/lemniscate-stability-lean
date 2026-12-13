import Migration.VariationAlgebra

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
variable {H : ℝ} {n : ℕ} {F : Family}
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

def primitiveT (F : Family) : Family := fun z t => ∫ u in (0:ℝ)..t, F z u

private def timePrimitive (hH : 0 ≤ H) (W : TimePath H) : TimePath H := by
  have c : Continuous (IccExtend hH W) := continuous_IccExtend_iff.mpr W.continuous
  have cp : Continuous (fun t => ∫ u in (0:ℝ)..t, IccExtend hH W u) :=
    continuous_iff_continuousAt.mpr fun t =>
      (c.integral_hasStrictDerivAt 0 t).hasDerivAt.continuousAt
  exact ⟨_,cp.comp continuous_subtype_val⟩

private def timePrimitiveL (hH : 0 ≤ H) : TimePath H →L[ℝ] TimePath H := by
  let L : TimePath H →ₗ[ℝ] TimePath H :=
    { toFun := timePrimitive hH
      map_add' := fun W V => ContinuousMap.ext fun t => intervalIntegral.integral_add
        ((continuous_IccExtend_iff.mpr W.continuous).intervalIntegrable 0 (t:ℝ))
        ((continuous_IccExtend_iff.mpr V.continuous).intervalIntegrable 0 (t:ℝ))
      map_smul' := fun r W => ContinuousMap.ext fun _ =>
        intervalIntegral.integral_const_mul r (IccExtend hH W) }
  refine LinearMap.mkContinuous (σ:=RingHom.id ℝ) (E:=TimePath H) (F:=TimePath H) L H ?_
  intro W
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro t
  change ‖∫ u in (0:ℝ)..(t:ℝ), IccExtend hH W u‖ ≤ H * ‖W‖
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C:=‖W‖)
    (fun _ _ => W.norm_coe_le_norm _)).trans
  rw [sub_zero,abs_of_nonneg t.property.1,mul_comm]
  exact mul_le_mul_of_nonneg_right t.property.2 (norm_nonneg _)

private theorem primitive_eq {W : Plane → TimePath H}
    (rep : ∀ z (t : Icc (0:ℝ) H), W z t = F z t) (hH : 0 ≤ H)
    (z : Plane) {t : ℝ} (ht : t ∈ Icc 0 H) :
    primitiveT F z t = ∫ u in (0:ℝ)..t, IccExtend hH (W z) u := by
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le ht.1] at hu
  have h : u ∈ Icc 0 H := ⟨hu.1,hu.2.trans ht.2⟩
  exact ((IccExtend_of_mem hH (W z) h).trans (rep z ⟨u,h⟩)).symm

theorem Regular.primitiveT (p : Regular H F) : Regular H (primitiveT F) := by
  obtain ⟨W,sm,rep⟩ := p
  by_cases hH : 0 ≤ H
  · have sl : ContDiff ℝ ∞ (timePrimitiveL hH) :=
      ContinuousLinearMap.contDiff (𝕜:=ℝ) (E:=TimePath H) (F:=TimePath H) (timePrimitiveL hH)
    exact ⟨timePrimitiveL hH ∘ W,sl.comp sm,fun z t => (primitive_eq rep hH z t.property).symm⟩
  · exact ⟨fun _ => 0,contDiff_const,fun _ t => (hH (t.property.1.trans t.property.2)).elim⟩

theorem Regular.primitiveT_rate (p : Regular H F) : Rate H (Parametric.primitiveT F) F := by
  obtain ⟨W,_,rep⟩ := p
  intro z t ht
  have hH := ht.1.le.trans ht.2.le
  have c : Continuous (IccExtend hH (W z)) := continuous_IccExtend_iff.mpr (W z).continuous
  have d := (c.integral_hasStrictDerivAt 0 t).hasDerivAt
  rw [IccExtend_of_mem hH (W z) (Ioo_subset_Icc_self ht),rep] at d
  apply d.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
  exact primitive_eq rep hH z (Ioo_subset_Icc_self hu)

theorem Jets.primitiveT_succ (p : Jets H n F) : Jets H (n+1) (primitiveT F) :=
  ⟨p.regular.primitiveT,F,p.regular.primitiveT_rate,p⟩

theorem Jets.primitiveT (p : Jets H n F) : Jets H n (primitiveT F) :=
  p.primitiveT_succ.down

theorem Jets.frozen {f : Plane → ℝ} (sm : ContDiff ℝ ∞ f) (n : ℕ) :
    Jets H n (fun z _ => f z) := by
  let L : ℝ →L[ℝ] TimePath H := ContinuousLinearMap.const ℝ (Icc (0:ℝ) H)
  have r : Regular H (fun z _ => f z) := ⟨L ∘ f,L.contDiff.comp sm,fun _ _ => rfl⟩
  cases n with
  | zero => exact r
  | succ j => exact ⟨r,fun _ _ => 0,fun z t _ => hasDerivAt_const t (f z),Jets.const H j 0⟩

theorem Regular.relabel (p : Regular H F) {g : Plane → Plane} (sm : ContDiff ℝ ∞ g) :
    Regular H (fun z t => F (g z) t) := by
  obtain ⟨W,sw,rep⟩ := p
  exact ⟨W ∘ g,sw.comp sm,fun z => rep (g z)⟩

theorem Jets.relabel (p : Jets H n F) {g : Plane → Plane} (sm : ContDiff ℝ ∞ g) :
    Jets H n (fun z t => F (g z) t) := by
  induction n generalizing F with
  | zero => exact p.regular.relabel sm
  | succ j ih =>
    obtain ⟨q,G,d,hg⟩ := p
    exact ⟨q.relabel sm,fun z t => G (g z) t,fun z => d (g z),ih hg⟩

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Jets.primitiveT
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Jets.frozen
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Jets.relabel
