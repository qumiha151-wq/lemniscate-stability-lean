import SolitonClassification.CurvatureRecognition

noncomputable section
open scoped ContDiff
namespace ClosedSimilarity.IntrinsicRecognition

theorem state_smooth {a b L : ℝ} (u : PeriodicSupportProfile a b L) :
    ContDiff ℝ ∞ (RadialTurns.state u) := by
  let S:=RadialTurns.state u
  have ds:=RadialTurns.state_deriv u
  have regular (n : ℕ) : ContDiff ℝ n S := by
    induction n with
    | zero =>
      exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun s=>(ds s).continuousAt)
    | succ n ih =>
      rw [Nat.cast_succ]
      apply contDiff_succ_iff_deriv.mpr
      refine ⟨fun s=>(ds s).differentiableAt,by simp,?_⟩
      have eqn : deriv S=fun s=>RadialTurns.field a b (S s) := funext fun s=>(ds s).deriv
      rw [eqn]
      have poly : ContDiff ℝ n (RadialTurns.field a b) := by
        apply contDiff_pi.mpr
        intro i
        fin_cases i <;> simp [RadialTurns.field] <;> fun_prop
      exact poly.comp ih
  exact contDiff_infty.mpr regular

theorem coordinates_smooth {a b L : ℝ} (u : PeriodicSupportProfile a b L) :
    ContDiff ℝ ∞ u.k ∧ ContDiff ℝ ∞ u.v ∧ ContDiff ℝ ∞ u.p ∧ ContDiff ℝ ∞ u.q := by
  have all:=contDiff_pi.mp (state_smooth u)
  exact ⟨all 0,all 1,all 2,all 3⟩

#print axioms coordinates_smooth
end ClosedSimilarity.IntrinsicRecognition
