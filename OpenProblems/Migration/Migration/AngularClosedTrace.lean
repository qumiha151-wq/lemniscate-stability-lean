import Migration.AngularConservation

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.RestartDuhamel.AngleRecovery
open Flow GeometricRate PhysicalModes

variable {a b : ℝ} {r : ℝ → ℝ} {θ : ℝ → ℝ → ℝ}

/-- The two native equations and the regularity of a phase and a scale on a
one-sided interval. No plane curve is part of these data. -/
structure SmoothNative (a b : ℝ) (r : ℝ → ℝ) (θ : ℝ → ℝ → ℝ) : Prop where
  densityContinuous : ContinuousOn (fun z : ℝ×ℝ => density r θ z.1 z.2) (Icc a b ×ˢ (univ : Set ℝ))
  densityC1 : ContDiffOn ℝ 1 (fun z : ℝ×ℝ => density r θ z.1 z.2) (Ioo a b ×ˢ (univ : Set ℝ))
  slice : ∀ t ∈ Icc a b, ContDiff ℝ 4 (θ t)
  periodic : ∀ t ∈ Icc a b, Function.Periodic (θ t) period
  radiusRate : ∀ t ∈ Ioo a b, HasDerivAt r (-r t*average (stress (θ t))) t
  angleRate : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun s => θ s x) (phaseRate (θ t) x) t

private theorem slice_continuous (S : SmoothNative a b r θ) {t : ℝ} (ht : t ∈ Icc a b) :
    Continuous (density r θ t) :=
  S.densityContinuous.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨ht,mem_univ _⟩)

private theorem coordinate_continuous (S : SmoothNative a b r θ) (L : ℂ →L[ℝ] ℝ) (x : ℝ) :
    ContinuousOn (fun t => coordinatePrimitive L r θ t x) (Icc a b) := by
  have c : Continuous (fun z : Icc a b × ℝ => L (density r θ z.1.val z.2)) :=
    L.continuous.comp (S.densityContinuous.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd) (fun z => ⟨z.1.property,mem_univ _⟩))
  rw [continuousOn_iff_continuous_domRestrict]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=volume)
    (f:=fun (t:Icc a b) y => L (density r θ t.val y)) c 0 x

/-- The displacement over a complete spatial period is conserved, including
both endpoints of a one-sided time interval. -/
theorem period_displacement (S : SmoothNative a b r θ) {t : ℝ} (ht : t ∈ Icc a b) :
    (∫ x in 0..period, density r θ t x) = ∫ x in 0..period, density r θ a x := by
  have ha : a ∈ Icc a b := ⟨le_rfl,ht.1.trans ht.2⟩
  have e (L : ℂ →L[ℝ] ℝ) : L (∫ x in 0..period, density r θ t x) = L (∫ x in 0..period, density r θ a x) := by
    let H := fun s => coordinatePrimitive L r θ s period
    have d (s : ℝ) (hs : s ∈ Ioo a t) : HasDerivAt H 0 s := by
      have i : s∈Ioo a b := ⟨hs.1,hs.2.trans_le ht.2⟩
      have j := Ioo_subset_Icc_self i
      simpa only [H,velocity_seam (S.slice s j) (S.periodic s j),sub_self] using
        primitive_time isOpen_Ioo S.densityC1 i (S.slice s j) (S.radiusRate s i) (S.angleRate s i) L period
    have c : ContinuousOn H (Icc a t) := (coordinate_continuous S L period).mono
      (Icc_subset_Icc le_rfl ht.2)
    have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 c d (intervalIntegrable_const (c:=(0:ℝ)))
    rw [intervalIntegral.integral_zero] at eq
    have final := sub_eq_zero.mp eq.symm
    change (∫ x in 0..period, L (density r θ t x))=(∫ x in 0..period, L (density r θ a x)) at final
    rwa [L.intervalIntegral_comp_comm ((slice_continuous S ht).intervalIntegrable ..),
      L.intervalIntegral_comp_comm ((slice_continuous S ha).intervalIntegrable ..)] at final
  exact Complex.ext (e Complex.reCLM) (e Complex.imCLM)

def positionFromPhase (p : ℝ → ℂ) (r : ℝ → ℝ) (θ : ℝ → ℝ → ℝ) (t x : ℝ) :=
  p t + ∫ y in 0..x, density r θ t y

/-- A closed launch for the native scalar equations reconstructs an actual
periodic plane curve. A positive scale at a slice makes it an immersion. -/
theorem reconstruct_closed (S : SmoothNative a b r θ) (p : ℝ → ℂ)
    (launch : (∫ x in 0..period, density r θ a x) = 0) {t : ℝ} (ht : t ∈ Icc a b) (pos : 0 < r t) :
    Function.Periodic (positionFromPhase p r θ t) period ∧
    ∀ x, HasDerivAt (positionFromPhase p r θ t) (density r θ t x) x ∧ density r θ t x ≠ 0 := by
  have c := slice_continuous S ht
  have pf : Function.Periodic (density r θ t) period := fun x => by
    simp only [density,S.periodic t ht x]
  constructor
  · intro x
    rw [positionFromPhase,positionFromPhase,pf.intervalIntegral_add_eq_add 0 x (fun s u => c.intervalIntegrable s u),
      zero_add,period_displacement S ht,launch,add_zero]
  · intro x
    refine ⟨(intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 x)
      c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt).const_add _,?_⟩
    exact mul_ne_zero (by exact_mod_cast pos.ne') (Complex.exp_ne_zero _)

end MigrationGeometry.RestartDuhamel.AngleRecovery
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.reconstruct_closed
