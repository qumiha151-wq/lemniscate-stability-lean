import LengthGrowth.TwoEnds.MovingInverse

/-! # Uniform right inverse on the two independently growing intervals -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Edge
variable {x y : Jet} {a : Profile} {K : E →L[ℂ] H} {J : D →L[ℂ] H}

variable {η : ℝ}

open Join
variable {L : ℝ → ℝ} {w l : ℝ}

variable {m : ℝ}


def UniformInverse (w η : ℝ) (D : ℝ → ℝ → Loads → PairFields → Prop) : Prop :=
  ∃ N C : ℝ, 5 ≤ N ∧ 0 ≤ C ∧ ∀ l m, N ≤ l → N ≤ m →
    Nonempty (MovingInverse l m w η C (D l m))

theorem reference_uniform (M : ArmModel a) (h : Matching.Front a)
    (c : ArmSolver M η) (r : Chart evenA η) :
    UniformInverse a.w η (ReferenceLaw M) := by
  have hw : 0 ≤ a.w := by linarith [h.freq.1]
  obtain ⟨N,n,j⟩ := joint_correction c r h
  obtain ⟨B,b,k⟩ := c.bound
  refine ⟨max 5 N,armBound c r B * 2,le_max_left _ _,
    mul_nonneg (armBound_nonneg c r b) (by norm_num),fun l m hl hm => ?_⟩
  obtain ⟨x,y⟩ := max_le_iff.mp hl
  obtain ⟨u,v⟩ := max_le_iff.mp hm
  obtain ⟨P⟩ := side_windows (n.trans y) hw
  obtain ⟨Q⟩ := side_windows (n.trans v) hw
  obtain ⟨d⟩ := j l m y v P Q
  exact ⟨corrected c r P Q h b k x u hw d⟩

/-- No symmetry, length ratio, choice of window, or small-norm condition
on the data enters this statement. The trace at time zero is free. -/
theorem reference_inverse (M : ArmModel a) (h : Matching.Front a) {ε : ℝ} (e : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η < ε ∧ η < 1/8 ∧ UniformInverse a.w η (ReferenceLaw M) := by
  obtain ⟨η,b,u,k,⟨c⟩,r,_⟩ := arm_solvers M h e
  exact ⟨η,b,u,k,reference_uniform M h c r⟩

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.reference_uniform
#print axioms LengthGrowth.TwoEnds.reference_inverse
