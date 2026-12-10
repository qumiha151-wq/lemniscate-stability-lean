import Migration.FourierEarlyImmersion

noncomputable section
open MeasureTheory
namespace MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare
open FourierWitness Flow RestartTube

def ChartEstimate (c E : ℝ) (V W : ℝ→ℝ) : Prop :=
  ∀ (ρ : ℝ) (γ T : ℝ→ℂ) (v w j z d e : ℝ→ℝ), AngularSlice γ T v w ρ →
    (∀x,HasDerivAt w (j x) x) → Continuous j → v (2*Real.pi)=v 0 → w (2*Real.pi)=w 0 →
    (∀x∈Set.Icc 0 (2*Real.pi),|v x-V x|≤1/64 ∧ |w x-W x|≤5/2) →
    (∀u,HasDerivAt z (d u) u) → (∀u,HasDerivAt d (e u) u) → Continuous e →
    z (2*Real.pi*ρ)=z 0 → d (2*Real.pi*ρ)=d 0 →
    (∫u in (0:ℝ)..2*Real.pi*ρ,(ρ*c)^4*squareForm 0 (curvature γ (u/ρ))
      (curvatureGradient γ (u/ρ)) (curvatureSecond γ (u/ρ)) (z u) (d u) (e u))≤
      E*∫u in (0:ℝ)..2*Real.pi*ρ,(z u)^2

theorem chart_of_budget (c E : ℝ) (V W : ℝ→ℝ) (clock : 0<c ∧ c≤1/160) (ecap : E≤11)
    (ref : ∀x∈Set.Icc 0 (2*Real.pi),earlyPotential (c*V x) (c^2*W x)+1/100≤E) :
    ChartEstimate c E V W := by
  intro ρ γ T v w j z d e frame dj cj pv pw near dz dd ce pz pd
  exact immersion c E ρ clock ecap γ T v w j V W z d e frame dj cj pv pw ref near dz dd ce pz pd

theorem chart_of_spatial (c E t : ℝ) (angle : List Raw) (den : ℕ) (clock : 0<c ∧ c≤1/160) (ecap : E≤11)
    (ref : ∀y,earlyPotential (spatialField angle den 1 t c y) (spatialField angle den 2 t c y)+1/100≤E) :
    ChartEstimate c E (spatialField angle den 1 t 1) (spatialField angle den 2 t 1) := by
  apply chart_of_budget _ _ _ _ clock ecap
  intro x _
  have co : c*(x/c)=x := by field_simp [clock.1.ne']
  have eq (n : ℕ) : spatialField angle den n t c (x/c)=c^n*spatialField angle den n t 1 x := by
    simp [spatialField,co]
  simpa only [eq,pow_one] using ref (x/c)

end MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.chart_of_spatial
