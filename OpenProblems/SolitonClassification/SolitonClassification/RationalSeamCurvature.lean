import SolitonClassification.RationalSeamInflectionCount
import SolitonClassification.CurvaturePeriodLattice
import SolitonClassification.SixfoldHalfInflection

noncomputable section
open Set SolitonClassification.Rotating
namespace ClosedSimilarity.AxisReturn.Sixfold.Tape

theorem variable_seam_return {u : Triple} {δ : ℝ} (root : residual δ u=0) :
    rotatingTrajectory (seed u) (u 2)=rotatingTrajectory (seed u) (-(u 2))+angleVector (2*δ) := by
  let x:=rotatingTrajectory (seed u)
  have v : 8*x (u 2) 1=0 := congrFun root 0
  have hv : x (u 2) 1=0 := by linarith
  have hq : x (u 2) 3=0 := congrFun root 1
  have ha : x (u 2) 5=δ := sub_eq_zero.mp (show x (u 2) 5-δ=0 from congrFun root 2)
  have hb : x (u 2) 4=0 := rotatingTrajectory_parameter_constant (seed u) (u 2)
  change x (u 2)=x (-(u 2))+angleVector (2*δ)
  rw [show x (-(u 2))=flip (x (u 2)) from symmetric_trajectory (u 1) (u 0) (u 2)]
  ext i;fin_cases i <;> simp [angleVector,flip,hb,hv,hq,ha]
  ring

theorem curvature_on_reflected_pairs {u : Triple} (hu : u∈box) {δ : ℝ}
    (root : residual δ u=0) (q : ℕ) :
    {s : ℝ | s∈Ico 0 ((q:ℝ)*(2*u 2)) ∧ rotatingK (seed u) s=0}.ncard=2*q ∧
      ∀s∈Ico 0 ((q:ℝ)*(2*u 2)),rotatingK (seed u) s=0 → deriv (rotatingK (seed u)) s≠0 := by
  obtain ⟨t,ht,z,d,unique⟩:=sixfold_half_inflection hu
  exact ClosedSimilarity.SixfoldSector.reflected_simple_zeros q ht
    (fun s=>congrFun (symmetric_trajectory (u 1) (u 0) s) 0)
    (rotatingTrajectory_coordinate_periodic (variable_seam_return root) 0 (by decide)) z d.ne unique

theorem curvature_periods_of_seam {u : Triple} (hu : u∈box) {δ : ℝ}
    (root : residual δ u=0) (H : ℝ) :
    Function.Periodic (rotatingK (seed u)) H ↔ ∃n : ℤ,H=(n:ℝ)*(2*u 2) := by
  obtain ⟨t,ht,z,d,unique⟩:=sixfold_half_inflection hu
  exact ClosedSimilarity.CurvaturePeriod.period_iff_integer_pair ht
    (fun s=>congrFun (symmetric_trajectory (u 1) (u 0) s) 0)
    (rotatingTrajectory_coordinate_periodic (variable_seam_return root) 0 (by decide)) z d unique H

end ClosedSimilarity.AxisReturn.Sixfold.Tape
#print axioms ClosedSimilarity.AxisReturn.Sixfold.Tape.curvature_on_reflected_pairs
#print axioms ClosedSimilarity.AxisReturn.Sixfold.Tape.curvature_periods_of_seam
