import Migration.FourierScales164to226
import Migration.FourierVerified224to226
import Migration.RiccatiMetricTransfer

noncomputable section
open MeasureTheory
namespace MigrationGeometry.NormalJacobi.Rounding.Input

private theorem CertifiedSource.actual_cap (s : CertifiedSource) (k : FieldIndex) (C : ℕ)
    (cert : (k.bound s.row).center+(k.bound s.row).error≤C*s.row.denominator) (t y : ℝ) :
    |s.arrays.spatial k t y|≤(C:ℝ) := by
  let v:=s.arrays.value k t (s.arrays.clock*y)
  have h:=s.field_agrees k t (s.arrays.clock*y)
  change v.cap=_ ∧ v.radius=_ at h
  have ⟨_,_,hd,_,_⟩:=of_decide_eq_true (show decide _=true from s.valid k)
  have hd' : (0:ℝ)<s.row.denominator := by exact_mod_cast hd
  rw [←s.actual_spatial k t y]
  change |v.actual|≤_
  calc
    |v.actual| = |(v.actual-v.center)+v.center| := by rw [sub_add_cancel]
    _ ≤ |v.actual-v.center|+|v.center| := abs_add_le .. 
    _ ≤ v.radius+v.cap := add_le_add v.error_bound v.cap_bound
    _ ≤ _ := by
      rw [h.1,h.2,←add_div]
      apply (div_le_iff₀ hd').2
      rw [add_comm]
      exact_mod_cast cert

namespace SourceBatch164to226

private def curvatureCaps (s : CertifiedSource) : Bool := decide
  (s.row.v.center+s.row.v.error≤5*s.row.denominator ∧
   s.row.w.center+s.row.w.error≤4*s.row.denominator ∧
   s.row.j.center+s.row.j.error≤4*s.row.denominator)

theorem all_curvature_caps : sources.all curvatureCaps=true := by
  set_option maxHeartbeats 0 in
  set_option maxRecDepth 100000 in
  decide +kernel

/-- A uniform C² perturbation of the actual curvature profile changes the
periodic quadratic-form lower margin by at most 7/1000 on these sources. -/
theorem perturbed_spectrum (s : CertifiedSource) (hs : s∈sources) (hw : ResidualWeights s)
    (t m : ℝ) (hm : m+7/1000≤1/40-(s.row.charge:ℝ)/MixedCertificate.scale)
    (K W J z z₁ z₂ : ℝ→ℝ) (ck : Continuous K) (cw : Continuous W) (cj : Continuous J)
    (near : ∀y∈Set.Icc 0 s.arrays.period,
      |K y-s.arrays.spatial .v t y|≤1/100000 ∧ |W y-s.arrays.spatial .w t y|≤1/100000 ∧
      |J y-s.arrays.spatial .j t y|≤1/100000)
    (dz : ∀y,HasDerivAt z (z₁ y) y) (dz₁ : ∀y,HasDerivAt z₁ (z₂ y) y) (cz₂ : Continuous z₂)
    (pz : z s.arrays.period=z 0) (pz₁ : z₁ s.arrays.period=z₁ 0) :
    (∫y in (0:ℝ)..s.arrays.period,squareForm 0 (K y) (W y) (J y) (z y) (z₁ y) (z₂ y)+
      m*((z y)^2+(z₁ y)^2))≤∫y in (0:ℝ)..s.arrays.period,(z y)^2 := by
  have scale:=arclength_scales s hs
  have caps:=of_decide_eq_true (List.all_eq_true.mp all_curvature_caps s hs)
  have ends (l : List Raw) : spatialField l s.arrays.witnessDen 0 t s.arrays.clock s.arrays.period =
      spatialField l s.arrays.witnessDen 0 t s.arrays.clock 0 := spatialField_ends _ _ _ _ _ scale.1.ne'
  have point (y : ℝ) (hy : y∈Set.Icc 0 s.arrays.period) := by
    have h:=s.real_matrix (List.all_eq_true.mp all_zero s hs) hw t (s.arrays.clock*y)
    dsimp only at h
    simp only [s.actual_spatial] at h
    have ht:=transfer_diagonal_margin (s.actual_cap .v 5 caps.1 t y)
      (s.actual_cap .w 4 caps.2.1 t y) (s.actual_cap .j 4 caps.2.2 t y)
      (near y hy).1 (near y hy).2.1 (near y hy).2.2 h.1 h.2 (loss:=7/1000) (by norm_num) (by norm_num)
    have margin : m≤1/40-(s.row.charge:ℝ)/MixedCertificate.scale-7/1000 := by linarith only [hm]
    exact And.intro ((add_le_add margin le_rfl).trans ht.1) ((add_le_add margin le_rfl).trans ht.2)
  exact periodic_riccati_bound K W J z z₁ z₂ (s.arrays.spatial .c t) (s.arrays.spatial .dc t)
    (s.arrays.spatial .b t) (s.arrays.spatial .db t) (s.arrays.spatial .a t) (s.arrays.spatial .da t)
    (by dsimp only [SourceArrays.period];exact div_nonneg (by positivity) scale.1.le) (fun y=>spatialField_deriv _ _ _ _ _ y)
    (fun y=>spatialField_deriv _ _ _ _ _ y) (fun y=>spatialField_deriv _ _ _ _ _ y) dz dz₁ ck cw cj cz₂
    (spatialField_continuous ..) (spatialField_continuous ..) (spatialField_continuous ..)
    (ends _) (ends _) (ends _) pz pz₁ (fun y hy=>(point y hy).1) (fun y hy=>(point y hy).2)

end SourceBatch164to226

theorem Verified224to226.perturbed_positive (s : CertifiedSource) (hs : s∈verified)
    (t : ℝ) (K W J z z₁ z₂ : ℝ→ℝ) (ck : Continuous K) (cw : Continuous W) (cj : Continuous J)
    (near : ∀y∈Set.Icc 0 s.arrays.period,
      |K y-s.arrays.spatial .v t y|≤1/100000 ∧ |W y-s.arrays.spatial .w t y|≤1/100000 ∧
      |J y-s.arrays.spatial .j t y|≤1/100000)
    (dz : ∀y,HasDerivAt z (z₁ y) y) (dz₁ : ∀y,HasDerivAt z₁ (z₂ y) y) (cz₂ : Continuous z₂)
    (pz : z s.arrays.period=z 0) (pz₁ : z₁ s.arrays.period=z₁ 0) :
    (∫y in (0:ℝ)..s.arrays.period,squareForm 0 (K y) (W y) (J y) (z y) (z₁ y) (z₂ y)+
      (13/1000)*((z y)^2+(z₁ y)^2))≤∫y in (0:ℝ)..s.arrays.period,(z y)^2 := by
  have old : s∈SourceBatch170to226.sources := List.mem_of_mem_drop (show s∈SourceBatch170to226.sources.drop _ from hs)
  have hall : s∈SourceBatch164to226.sources := List.mem_append.mpr (Or.inr old)
  exact SourceBatch164to226.perturbed_spectrum s hall (weights s hs) t (13/1000)
    ((by norm_num : (13/1000:ℝ)+7/1000≤20100937703/10^12).trans (gap_floor s hs))
    K W J z z₁ z₂ ck cw cj near dz dz₁ cz₂ pz pz₁

end MigrationGeometry.NormalJacobi.Rounding.Input
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Verified224to226.perturbed_positive
