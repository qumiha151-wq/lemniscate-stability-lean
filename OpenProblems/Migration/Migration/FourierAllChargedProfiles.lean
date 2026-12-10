import Migration.FourierFullPhysicalTable

noncomputable section
open MeasureTheory
namespace MigrationGeometry.NormalJacobi.Rounding.Input

private theorem cap_of_raw (s : CertifiedSource) (k : FieldIndex) (b : ℕ)
    (bound : (k.bound s.row).center+(k.bound s.row).error≤b*s.row.denominator) (t y : ℝ) :
    |s.arrays.spatial k t y|≤(b:ℝ) := by
  let v:=s.arrays.value k t (s.arrays.clock*y)
  have h:=s.field_agrees k t (s.arrays.clock*y)
  change v.cap=_ ∧ v.radius=_ at h
  have ⟨_,_,d,_,_⟩:=of_decide_eq_true (show decide _=true from s.valid k)
  have pos : (0:ℝ)<s.row.denominator := by exact_mod_cast d
  rw [←s.actual_spatial k t y]
  change |v.actual|≤_
  calc
    _ = |(v.actual-v.center)+v.center| := by rw [sub_add_cancel]
    _ ≤ v.radius+v.cap := (abs_add_le ..).trans (add_le_add v.error_bound v.cap_bound)
    _ ≤ _ := by
      rw [h.1,h.2,←add_div]
      apply (div_le_iff₀ pos).2
      rw [add_comm]
      exact_mod_cast bound

theorem CertifiedSource.registered_jet_caps (s : CertifiedSource) (hr : s.row∈allRows) (t y : ℝ) :
    |s.arrays.spatial .v t y|≤6 ∧ |s.arrays.spatial .w t y|≤5 ∧ |s.arrays.spatial .j t y|≤7 := by
  have caps:=of_decide_eq_true (List.all_eq_true.mp full_caps_checked s.row hr)
  exact ⟨cap_of_raw s .v 6 caps.1 t y,cap_of_raw s .w 5 caps.2.1 t y,cap_of_raw s .j 7 caps.2.2.1 t y⟩

/-- The same curvature-jet tolerance works at every active physical half.
The input source, its three raw matrix weights and the physical lookup are explicit. -/
theorem CertifiedSource.physical_charged_profile (s : CertifiedSource) (hr : s.row∈allRows)
    (hz : s.arrays.realZero=true) (hw : ResidualWeights s)
    (n : ℕ) (q : MixedCertificate.Charges) (half : n=2*s.row.source ∨ n=2*s.row.source+1)
    (data : MixedCertificate.rows[n]?=some (some q)) (t : ℝ)
    (K W J z z₁ z₂ : ℝ→ℝ) (ck : Continuous K) (cw : Continuous W) (cj : Continuous J)
    (near : ∀y∈Set.Icc 0 s.arrays.period,
      |K y-s.arrays.spatial .v t y|≤1/250000 ∧ |W y-s.arrays.spatial .w t y|≤1/250000 ∧
      |J y-s.arrays.spatial .j t y|≤1/250000)
    (dz : ∀y,HasDerivAt z (z₁ y) y) (dz₁ : ∀y,HasDerivAt z₁ (z₂ y) y) (cz₂ : Continuous z₂)
    (pz : z s.arrays.period=z 0) (pz₁ : z₁ s.arrays.period=z₁ 0) :
    (∫y in (0:ℝ)..s.arrays.period,squareForm 0 (K y) (W y) (J y) (z y) (z₁ y) (z₂ y)+
      (1/40-(q.total:ℝ)/MixedCertificate.scale)*((z y)^2+(z₁ y)^2))≤∫y in (0:ℝ)..s.arrays.period,(z y)^2 := by
  by_cases clock : s.arrays.clock=0
  · simp [SourceArrays.period,clock]
  have nonneg : 0≤s.arrays.clock := by unfold SourceArrays.clock;positivity
  have caps:=of_decide_eq_true (List.all_eq_true.mp full_caps_checked s.row hr)
  have tube:=(bounds_at_half n q data).1
  have charge:=charge_at_half s.row hr n q half data
  have cost : s.row.charge+4700000000≤q.total := by unfold MixedCertificate.Charges.total;omega
  have cost' : (s.row.charge:ℝ)+4700000000≤q.total := by exact_mod_cast cost
  have margin : (1/40:ℝ)-(q.total:ℝ)/MixedCertificate.scale≤
      1/40-(s.row.charge:ℝ)/MixedCertificate.scale-47/10000 := by
    norm_num [MixedCertificate.scale]
    linarith only [cost']
  have point (y : ℝ) (hy : y∈Set.Icc 0 s.arrays.period) := by
    have h:=s.real_matrix hz hw t (s.arrays.clock*y)
    dsimp only at h
    simp only [s.actual_spatial] at h
    have p:=transfer_diagonal_margin (cap_of_raw s .v 6 caps.1 t y)
      (cap_of_raw s .w 5 caps.2.1 t y) (cap_of_raw s .j 7 caps.2.2.1 t y)
      (near y hy).1 (near y hy).2.1 (near y hy).2.2 h.1 h.2 (loss:=47/10000) (by norm_num) (by norm_num)
    exact And.intro ((add_le_add margin le_rfl).trans p.1) ((add_le_add margin le_rfl).trans p.2)
  have ends (l : List Raw) : spatialField l s.arrays.witnessDen 0 t s.arrays.clock s.arrays.period=
      spatialField l s.arrays.witnessDen 0 t s.arrays.clock 0 := spatialField_ends _ _ _ _ _ clock
  exact periodic_riccati_bound K W J z z₁ z₂ (s.arrays.spatial .c t) (s.arrays.spatial .dc t)
    (s.arrays.spatial .b t) (s.arrays.spatial .db t) (s.arrays.spatial .a t) (s.arrays.spatial .da t)
    (by unfold SourceArrays.period;exact div_nonneg (by positivity) nonneg)
    (fun y=>spatialField_deriv _ _ _ _ _ y) (fun y=>spatialField_deriv _ _ _ _ _ y)
    (fun y=>spatialField_deriv _ _ _ _ _ y) dz dz₁ ck cw cj cz₂
    (spatialField_continuous ..) (spatialField_continuous ..) (spatialField_continuous ..)
    (ends _) (ends _) (ends _) pz pz₁ (fun y hy=>(point y hy).1) (fun y hy=>(point y hy).2)

end MigrationGeometry.NormalJacobi.Rounding.Input
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.CertifiedSource.physical_charged_profile
