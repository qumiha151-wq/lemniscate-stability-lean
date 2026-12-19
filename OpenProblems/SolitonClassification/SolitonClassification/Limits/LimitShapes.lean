import SolitonClassification.Limits.StraightPassages

/-! # An ellipse or straight diameters for every high-stress limit -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem Trace.classify {Y W : ℝ → ℂ} (a : Trace Y W) : Ellipse Y W ∨ Straight Y W := by
  by_cases k : Y 0=0
  · exact .inr (a.straight k)
  exact .inl (a.ellipse k)

theorem Trace.speed {Y W : ℝ → ℂ} (a : Trace Y W) {t : ℝ} (h : 0<‖W t‖) :
    ‖deriv Y t‖=γ := by
  rw [(a.velocity h).deriv,norm_mul,axis_unit h,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos γ_pos]

theorem Trace.limit_law {p : ℕ → Profile} {Y W : ℝ → ℂ}
    (h : Convergence (fun n => (p n).slow) Y W) :
    Trace Y W ∧ (Ellipse Y W ∨ Straight Y W) :=
  ⟨Profile.trace h,(Profile.trace h).classify⟩

/-- A sequence of genuine closed profiles is all that is required.
No symmetry, period bounds, or stress lower bound is imposed. -/
theorem high_stress_limits (p : ℕ → Profile) (h : Tendsto (fun n => (p n).H) atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Y W,
      Convergence (fun n => (p (φ n)).slow) Y W ∧
      Trace Y W ∧ (Ellipse Y W ∨ Straight Y W) := by
  obtain ⟨φ,i,Y,W,g⟩ := Profile.compact h
  exact ⟨φ,i,Y,W,g,Trace.limit_law g⟩

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Trace.speed
#print axioms ClosedSimilarity.Limits.Trace.limit_law
#print axioms ClosedSimilarity.Limits.high_stress_limits
