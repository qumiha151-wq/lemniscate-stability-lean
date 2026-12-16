import Migration.WaveTransport
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Module

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace
namespace MigrationGeometry.Wave
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A coordinate with prescribed speed on the whole real line. -/
theorem coordinate {r : ℝ → ℝ} (h : Continuous r) (pr : ∀ s, 0 < r s) :
    ∃ θ : ℝ → ℝ, θ 0 = 0 ∧ StrictMono θ ∧ ∀ x, HasDerivAt θ (r x) x := by
  let θ := fun x => ∫ z in (0:ℝ)..x, r z
  have d (x : ℝ) : HasDerivAt θ (r x) x :=
    intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 x)
      (h.stronglyMeasurable.stronglyMeasurableAtFilter) h.continuousAt
  exact ⟨θ,by simp [θ],strictMono_of_deriv_pos fun z => (d z).deriv.symm ▸ pr z,d⟩

theorem oscillator {X U : ℝ → E} {θ r : ℝ → ℝ}
    (h0 : θ 0 = 0) (phase : ∀ x, HasDerivAt θ (r x) x)
    (xdir : ∀ x, HasDerivAt X (r x • U x) x)
    (udir : ∀ x, HasDerivAt U ((-r x) • X x) x) (x : ℝ) :
    X x = Real.cos (θ x) • X 0 + Real.sin (θ x) • U 0 ∧
    U x = -(Real.sin (θ x)) • X 0 + Real.cos (θ x) • U 0 := by
  let a := fun z => Real.cos (θ z) • X z - Real.sin (θ z) • U z
  let b := fun z => Real.sin (θ z) • X z + Real.cos (θ z) • U z
  have da (z : ℝ) : HasDerivAt a 0 z := by
    have w := (((phase z).cos).smul (xdir z)).sub (((phase z).sin).smul (udir z))
    convert w using 1 <;> try rfl
    module
  have db (z : ℝ) : HasDerivAt b 0 z := by
    have w := (((phase z).sin).smul (xdir z)).add (((phase z).cos).smul (udir z))
    convert w using 1 <;> try rfl
    module
  have e := is_const_of_deriv_eq_zero
    (show Differentiable ℝ a from fun z => (da z).differentiableAt) (fun z => (da z).deriv) x 0
  have f := is_const_of_deriv_eq_zero
    (show Differentiable ℝ b from fun z => (db z).differentiableAt) (fun z => (db z).deriv) x 0
  simp only [a,b,h0,Real.cos_zero,Real.sin_zero,zero_smul,one_smul,sub_zero,zero_add] at e f
  rw [← e,← f]
  constructor
  · calc
      _ = (Real.sin (θ x)^2 + Real.cos (θ x)^2) • X x := by rw [Real.sin_sq_add_cos_sq,one_smul]
      _ = _ := by module
  · calc
      _ = (Real.sin (θ x)^2 + Real.cos (θ x)^2) • U x := by rw [Real.sin_sq_add_cos_sq,one_smul]
      _ = _ := by module

end MigrationGeometry.Wave
#print axioms MigrationGeometry.Wave.oscillator
#print axioms MigrationGeometry.Wave.coordinate
