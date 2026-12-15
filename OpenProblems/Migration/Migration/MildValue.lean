import Migration.MildRecovery

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
open PhysicalModes GeometricRate Flow ProjectedAngle Evolution HeightWeight HeatBudget
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable (P : ℕ → Panel) (k : ℕ → ℝ) (u : ℕ → ℝ → ℝ → ℝ)

/-- Only the value of curvature is compared here. A single phase is used
on the given slice, but phases on different slices may be unrelated. -/
def Value : Test := fun j i z =>
  ∃ φ ∈ Icc 0 period, ∀ x ∈ Icc 0 period,
    |(P j).factorAt z.1 ((P i).t z.2) (k i) * curvature ((P j).atCountdown z.1 ((P i).t z.2)) x
      - u i z.2 (x+φ)| < 1/50000

def ImprovesValue : Prop :=
  ∀ j ≤ 453, ∀ a ∈ Ioc 0 (P j).S, Before P (Guarded P (Interior P k u)) j a →
    Prior P k j a → Safe P j a → AllSlices P (Enclosure P k u) j a →
    AllSlices P (Value P k u) j a

variable {P k u}

theorem Plan.upgrade (p : Plan P k) (d : Scales P k u) (test : ImprovesValue P k u) :
    Improves P k (Interior P k u) (Enclosure P k u) := by
  intro j hj a ha before prior safe weak i hi s hs w
  obtain ⟨φ,hφ,strict⟩ := test j hj a ha before prior safe weak i hi s hs w
  refine ⟨φ,hφ,?_⟩
  intro x hx
  change max (50000*|(P j).factorAt a ((P i).t s) (k i) *
    curvature ((P j).atCountdown a ((P i).t s)) x - u i s (x+φ)|)
    (|((P j).factorAt a ((P i).t s) (k i))^3 *
    curvatureSecond ((P j).atCountdown a ((P i).t s)) x|/6) < 1
  have val : |(P j).factorAt a ((P i).t s) (k i) *
    curvature ((P j).atCountdown a ((P i).t s)) x - u i s (x+φ)| < 1/50000 := strict x hx
  have jet := p.second_cap d hi hj hs (Ioc_subset_Icc_self ha) w safe weak x
  exact max_lt_iff.mpr ⟨by linarith only [val],by linarith only [jet]⟩

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Plan.upgrade
