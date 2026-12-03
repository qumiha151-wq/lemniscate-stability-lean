import Migration.NormalPathVariation
import Migration.PathResidualTransfer
import Migration.BendingVariation

noncomputable section
open Set MeasureTheory
set_option backward.isDefEq.respectTransparency false
namespace MigrationGeometry.Flow.SmoothPeriodicImmersion
variable {I : Set ℝ} (C : SmoothPeriodicImmersion I)

/-- Spatial supremum of the actual absolute normal speed in a fixed period. -/
def normalSpeedSup (U : ℝ→ℝ→ℝ) (t : ℝ) : ℝ :=
  sSup ((fun u=>|U t u|) '' Icc 0 C.period)

private theorem normal_speed_eq {U : ℝ→ℝ→ℝ} (path : C.IsNormalPath U)
    {t : ℝ} (ht : t∈I) (u : ℝ) : ‖C.velocity t u‖=|U t u| := by
  rw [(C.position_time_hasDerivAt ht u).unique (path t ht u),norm_smul,Real.norm_eq_abs,
    normal_unit (C.immersion t ht),mul_one]

theorem normalSpeedSup_continuousOn {U : ℝ→ℝ→ℝ} (path : C.IsNormalPath U) :
    ContinuousOn (C.normalSpeedSup U) I := by
  have joint : Continuous (fun z : I×ℝ=>‖C.velocity z.1.1 z.2‖) :=
    C.velocity_joint_smooth.continuousOn.norm.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun z=>⟨z.1.2,mem_univ _⟩)
  have m:=isCompact_Icc.continuous_sSup (K:=Icc 0 C.period) (f:=fun (t : I) u=>‖C.velocity t u‖) joint
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply m.congr
  intro t
  change sSup ((fun u=>‖C.velocity t u‖) '' Icc 0 C.period)=
    sSup ((fun u=>|U t u|) '' Icc 0 C.period)
  simp only [C.normal_speed_eq path t.2]

theorem normal_speed_le_sup {U : ℝ→ℝ→ℝ} (path : C.IsNormalPath U)
    {t : ℝ} (ht : t∈I) (u : ℝ) : |U t u|≤C.normalSpeedSup U t := by
  have cv : Continuous (fun v=>|U t v|) := by
    simpa only [C.normal_speed_eq path ht] using (C.velocity_slice_smooth ht).continuous.norm
  obtain ⟨v,hv,e⟩:=(C.velocity_periodic ht).exists_mem_Ico₀ C.period_pos u
  apply le_csSup (s:=(fun v=>|U t v|) '' Icc 0 C.period)
  · exact isCompact_Icc.bddAbove_image cv.continuousOn
  · refine ⟨v,⟨hv.1,hv.2.le⟩,?_⟩
    change |U t v|=|U t u|
    rw [←C.normal_speed_eq path ht v,←C.normal_speed_eq path ht u,e]

/-- The launch interval is in real time. An integrable speed envelope may
be singular at individual launch times. -/
theorem normalPath_label_distance {U : ℝ→ℝ→ℝ} (path : C.IsNormalPath U)
    {a b : ℝ} (ab : a≤b) (slab : Icc a b⊆I) {B : ℝ→ℝ}
    (integ : IntervalIntegrable B volume a b)
    (bound : ∀u,∀ᵐ t, t∈Ioc a b → |U t u|≤B t) (u : ℝ) :
    ‖C.position b u-C.position a u‖≤∫t in a..b,B t := by
  have cv:=(joint_smooth_time_slice C.velocity_joint_smooth u).continuousOn.mono slab
  have cp:=(joint_smooth_time_slice C.joint_smooth u).continuousOn.mono slab
  have d (t : ℝ) (ht : t∈Ioo a b) := C.position_time_hasDerivAt (slab ⟨ht.1.le,ht.2.le⟩) u
  have ft:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ab cp d (cv.intervalIntegrable_of_Icc ab)
  rw [← ft]
  apply intervalIntegral.norm_integral_le_of_norm_le ab _ integ
  filter_upwards [bound u] with t h ht
  rw [C.normal_speed_eq path (slab ⟨ht.1.le,ht.2⟩)]
  exact h ht

/-- On a family registered in launch parameter, its last member is the
reference and its first member covers the entire actual terminal image. -/
theorem normalSup_separates_timeSlices {J : Set ℝ} (X : SmoothPeriodicImmersion J)
    {t₀ t₁ : J} {U : ℝ→ℝ→ℝ} (path : C.IsNormalPath U)
    (H : ℂ→L[ℝ]ℝ) (hH : ‖H‖≤1) {a b hi lo : ℝ} (ab : a≤b) (slab : Icc a b⊆I)
    (early : ∀u,H (X.position t₀ u)≤hi) (reference : ∀u,lo≤H (C.position b u))
    (terminal : range (X.position t₁)⊆range (C.position a))
    (gap : (∫t in a..b,C.normalSpeedSup U t)<lo-hi) :
    ∃line : ℝ,(∀u,H (X.position t₀ u)<line) ∧ ∀u,line<H (X.position t₁ u) := by
  let cost:=∫t in a..b,C.normalSpeedSup U t
  change cost<lo-hi at gap
  refine ⟨(hi+lo-cost)/2,fun u=>by linarith [early u],?_⟩
  intro u
  obtain ⟨v,hv⟩:=terminal (mem_range_self u)
  have m:=C.normalPath_label_distance path ab slab
    (((C.normalSpeedSup_continuousOn path).mono slab).intervalIntegrable_of_Icc ab)
    (fun x=>ae_of_all _ fun t ht=>C.normal_speed_le_sup path (slab ⟨ht.1.le,ht.2⟩) x) v
  have h:=H.le_opNorm (C.position b v-C.position a v)
  rw [map_sub,Real.norm_eq_abs] at h
  have le:=(le_abs_self _).trans (h.trans ((mul_le_mul_of_nonneg_right hH (norm_nonneg _)).trans (by simpa using m)))
  rw [←hv]
  change _ ≤ cost at le
  linarith only [le,reference v,gap]

/-- Successive subintervals may have different material labels, periods
and normal parametrizations. Image inclusions at the joins suffice. -/
theorem piecewise_normalSup_separates {J : Set ℝ} (X : SmoothPeriodicImmersion J)
    {t₀ t₁ : J} {n : ℕ} {I' : ℕ→Set ℝ} (P : (j : ℕ)→SmoothPeriodicImmersion (I' j))
    (τ : ℕ→ℝ) (U : ℕ→ℝ→ℝ→ℝ) (B : ℕ→ℝ→ℝ) (K : ℕ→Set ℂ)
    (H : ℂ→L[ℝ]ℝ) (hH : ‖H‖≤1) {hi lo : ℝ}
    (early : ∀u,H (X.position t₀ u)≤hi) (late : range (X.position t₁)⊆K 0)
    (reference : ∀z∈K n,lo≤H z)
    (path : ∀j<n,(P j).IsNormalPath (U j))
    (ab : ∀j<n,τ j≤τ (j+1)) (slab : ∀j<n,Icc (τ j) (τ (j+1))⊆I' j)
    (start : ∀j<n,K j⊆range ((P j).position (τ j)))
    (finish : ∀j<n,range ((P j).position (τ (j+1)))⊆K (j+1))
    (integ : ∀j<n,IntervalIntegrable (B j) volume (τ j) (τ (j+1)))
    (bound : ∀j<n,∀u,∀ᵐ t, t∈Ioc (τ j) (τ (j+1)) → |U j t u|≤B j t)
    (gap : (∑j∈Finset.range n,∫t in (τ j)..(τ (j+1)),B j t)<lo-hi) :
    ∃line : ℝ,(∀u,H (X.position t₀ u)<line) ∧ ∀u,line<H (X.position t₁ u) := by
  let cost:=fun j=>∫t in (τ j)..(τ (j+1)),B j t
  change (∑j∈Finset.range n,cost j)<lo-hi at gap
  have travel (u : ℝ) (k : ℕ) (hk : k≤n) :
      ∃z∈K k,H z≤H (X.position t₁ u)+∑j∈Finset.range k,cost j := by
    induction k with
    | zero => exact ⟨_,late (mem_range_self u),by simp⟩
    | succ k ih =>
      have kn : k<n := by omega
      obtain ⟨z,hz,prior⟩:=ih (by omega)
      obtain ⟨v,hv⟩:=start k kn hz
      let y:=(P k).position (τ (k+1)) v
      refine ⟨y,finish k kn (mem_range_self v),?_⟩
      have dist:=(P k).normalPath_label_distance (path k kn) (ab k kn) (slab k kn)
        (integ k kn) (bound k kn) v
      change ‖y-(P k).position (τ k) v‖≤cost k at dist
      rw [hv] at dist
      have norm:=H.le_opNorm (y-z)
      rw [map_sub,Real.norm_eq_abs] at norm
      have le:=(le_abs_self _).trans (norm.trans
        ((mul_le_mul_of_nonneg_right hH (norm_nonneg _)).trans (by simpa using dist)))
      rw [Finset.sum_range_succ]
      linarith only [prior,le]
  refine ⟨(hi+lo-(∑j∈Finset.range n,cost j))/2,fun u=>by linarith [early u],?_⟩
  intro u
  obtain ⟨z,hz,m⟩:=travel u n le_rfl
  linarith only [reference z hz,m,gap]

end MigrationGeometry.Flow.SmoothPeriodicImmersion
#print axioms MigrationGeometry.Flow.SmoothPeriodicImmersion.normalSup_separates_timeSlices
#print axioms MigrationGeometry.Flow.SmoothPeriodicImmersion.piecewise_normalSup_separates
