import Migration.SlopeChain
import Migration.SlopeLaunch

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
open PhysicalModes GeometricRate Flow ProjectedAngle Evolution HeightWeight HeatBudget
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {P : ℕ → Panel} {k : ℕ → ℝ} {u : ℕ → ℝ → ℝ → ℝ}
  {i j : ℕ} {a s l b : ℝ}

/-- The strict value improvement is a conclusion. In particular neither
the weak test nor any unknown shape estimates on the current launch
are needed to obtain it. -/
theorem Plan.value (p : Plan P k) (d : Wide P k u) (data : UniformData P k u)
    (near : SmallSource P k) (money : Affordable P k) (close : CloseLaunch P k u)
    (hj : j ≤ 453) (ha : a ∈ Icc 0 (P j).S)
    (prior : Before P (Guarded P (Interior P k u)) j a) :
    AllSlices P (Value P k u) j a := by
  intro i hi s hs w
  have z := p.across d data near hi hj hs ha w prior
  have ini := close i (hi.trans hj) s hs
  rw [← trace_initial] at ini
  have bd := money.prefix hi hj
  have cr := (credit_mem (k i) (sub_nonneg.mpr (p.age_le hi hj hs ha w))).2
  have top : Shifted ((P j).traceAt (k i) ((P i).t s) a) (u i s) (19/10^6) :=
    (z.trans ini).mono (by linarith only [bd,cr])
  obtain ⟨φ,mem,h⟩ := top.phase (d.periodic (hi.trans hj) hs)
  exact ⟨φ,mem,fun x _ => (h x).trans_lt (by norm_num : (19:ℝ)/10^6 < 1/50000)⟩

theorem Plan.improves_value (p : Plan P k) (d : Wide P k u) (data : UniformData P k u)
    (near : SmallSource P k) (money : Affordable P k) (close : CloseLaunch P k u) :
    ImprovesValue P k u :=
  fun _ hj _ ha prior _ _ _ =>
    p.value d data near money close hj (Ioc_subset_Icc_self ha) prior

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Plan.value
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Plan.improves_value
