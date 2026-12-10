import Migration.FourierRealSourceMargin
import Migration.CrossRawSpatialClock

noncomputable section
open MeasureTheory
namespace MigrationGeometry.NormalJacobi.Rounding.Input

def SourceArrays.clock (a : SourceArrays) : ℝ := (a.rootDen:ℝ)/a.rootNum
def SourceArrays.period (a : SourceArrays) : ℝ := 2*Real.pi/a.clock
def SourceArrays.spatial (a : SourceArrays) (k : FieldIndex) (t : ℝ) : ℝ → ℝ :=
  spatialField (a.raw k) (a.spec k).sourceDen (a.spec k).order t a.clock

private theorem CertifiedSource.root_pos (s : CertifiedSource) : 0<s.arrays.rootNum := by
  have ⟨hd,_,_,_,_⟩:=of_decide_eq_true (show decide _=true from s.valid .v)
  by_contra! h
  have z : s.arrays.rootNum=0 := Nat.eq_zero_of_le_zero h
  simp [Spec.divisor,SourceArrays.spec,z] at hd

theorem CertifiedSource.actual_spatial (s : CertifiedSource) (k : FieldIndex) (t y : ℝ) :
    (s.arrays.value k t (s.arrays.clock*y)).actual = s.arrays.spatial k t y := by
  have ⟨hd,hg,_,_,_⟩:=of_decide_eq_true (show decide _=true from s.valid k)
  have hden : 0<(s.arrays.spec k).sourceDen := by
    by_contra! hn
    have z : (s.arrays.spec k).sourceDen=0 := Nat.eq_zero_of_le_zero hn
    simp [Spec.divisor,z] at hd
  exact rawField_actual_spatial _ _ _ _ s.root_pos hden hg

/-- Three coefficient sums yield the spatial integral bound for all periodic
variations of a certified source, at every real time phase and at the
source's own arclength scaling. -/
theorem CertifiedSource.periodic_spectrum (s : CertifiedSource) (hz : s.arrays.realZero=true)
    (hw : ResidualWeights s) (t : ℝ) (z z₁ z₂ : ℝ → ℝ)
    (dz : ∀y,HasDerivAt z (z₁ y) y) (dz₁ : ∀y,HasDerivAt z₁ (z₂ y) y)
    (cz₂ : Continuous z₂) (pz : z s.arrays.period=z 0) (pz₁ : z₁ s.arrays.period=z₁ 0) :
    (∫ y in (0:ℝ)..s.arrays.period,
      squareForm 0 (s.arrays.spatial .v t y) (s.arrays.spatial .w t y) (s.arrays.spatial .j t y)
        (z y) (z₁ y) (z₂ y)+(1/40-(s.row.charge:ℝ)/MixedCertificate.scale)*((z y)^2+(z₁ y)^2)) ≤
        ∫ y in (0:ℝ)..s.arrays.period,(z y)^2 := by
  by_cases h : s.arrays.clock=0
  · simp [SourceArrays.period,h]
  have ends (l : List Raw) : spatialField l s.arrays.witnessDen 0 t s.arrays.clock s.arrays.period =
      spatialField l s.arrays.witnessDen 0 t s.arrays.clock 0 := spatialField_ends _ _ _ _ _ h
  have at_phase (y : ℝ) := s.real_matrix hz hw t (s.arrays.clock*y)
  dsimp only at at_phase
  simp only [s.actual_spatial] at at_phase
  exact periodic_riccati_bound _ _ _ z z₁ z₂ (s.arrays.spatial .c t) (s.arrays.spatial .dc t)
    (s.arrays.spatial .b t) (s.arrays.spatial .db t) (s.arrays.spatial .a t) (s.arrays.spatial .da t)
    (by dsimp [SourceArrays.period,SourceArrays.clock]; positivity)
    (fun y=>spatialField_deriv _ _ _ _ _ y) (fun y=>spatialField_deriv _ _ _ _ _ y)
    (fun y=>spatialField_deriv _ _ _ _ _ y) dz dz₁
    (spatialField_continuous ..) (spatialField_continuous ..) (spatialField_continuous ..)
    cz₂ (spatialField_continuous ..) (spatialField_continuous ..) (spatialField_continuous ..)
    (ends _) (ends _) (ends _) pz pz₁ (fun y _=>(at_phase y).1) (fun y _=>(at_phase y).2)

end MigrationGeometry.NormalJacobi.Rounding.Input
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.CertifiedSource.periodic_spectrum
