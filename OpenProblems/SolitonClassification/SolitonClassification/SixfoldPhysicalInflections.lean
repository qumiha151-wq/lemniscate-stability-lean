import SolitonClassification.SixfoldHalfInflection
import SolitonClassification.SixfoldInflectionCount

noncomputable section
open Set SolitonClassification.Rotating
namespace ClosedSimilarity.AxisReturn.Sixfold.Tape

/-- The zeros are counted on a half-open period of the actual physical
arclength parametrization. Their curvature derivatives are all nonzero. -/
theorem sixfold_twelve_inflections {u : Triple} (hu : u∈box)
    (root : residual (Real.pi/6) u=0) :
    {s : ℝ | s∈Ico 0 (12*u 2) ∧ rotatingK (seed u) s=0}.ncard=12 ∧
      ∀s∈Ico 0 (12*u 2),rotatingK (seed u) s=0 → deriv (rotatingK (seed u)) s≠0 := by
  obtain ⟨t,ht,z,d,unique⟩:=sixfold_half_inflection hu
  apply ClosedSimilarity.SixfoldSector.twelve_simple_zeros ht _ _ z d.ne unique
  · exact fun s => congrFun (symmetric_trajectory (u 1) (u 0) s) 0
  · let x:=rotatingTrajectory (seed u)
    have v : 8*x (u 2) 1=0 := congrFun root 0
    have hv : x (u 2) 1=0 := by linarith
    have hq : x (u 2) 3=0 := congrFun root 1
    have hb : x (u 2) 4=0 := rotatingTrajectory_parameter_constant (seed u) (u 2)
    have he : x (u 2)=x (-(u 2))+angleVector (2*x (u 2) 5) := by
      rw [show x (-(u 2))=flip (x (u 2)) from symmetric_trajectory (u 1) (u 0) (u 2)]
      ext i;fin_cases i <;> simp [angleVector,flip,hb,hv,hq]
      ring
    intro s
    simpa [rotatingK,angleVector] using congrFun (rotatingTrajectory_quasiperiodic he s) 0

end ClosedSimilarity.AxisReturn.Sixfold.Tape
#print axioms ClosedSimilarity.AxisReturn.Sixfold.Tape.sixfold_twelve_inflections
