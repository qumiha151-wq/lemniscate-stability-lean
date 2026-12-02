import SolitonClassification.SixfoldActualHalfArc
import SolitonClassification.SixfoldPhysicalEmbedding

noncomputable section
open Set SolitonClassification.Rotating
namespace ClosedSimilarity.AxisReturn.Sixfold.Tape

/-- Every exact sixfold return in the checked box is an embedded curve on its
physical parameter circle. Only the state enclosure is needed for this implication. -/
theorem sixfold_root_embedding {u : Triple} (hu : u∈box)
    (root : residual (Real.pi/6) u=0) :
    ∃g : AddCircle (12*u 2) → ℝ×ℝ, Topology.IsClosedEmbedding g ∧
      ∀s : ℝ,g (s:AddCircle (12*u 2))=(rotatingX (seed u) s,rotatingY (seed u) s) := by
  obtain ⟨ray0,ray1⟩:=sixfold_seam_radii hu
  have inj := Geometry.physical_period_injective root (time_positive hu) ray0 ray1
    (sixfold_half_injective hu) (sixfold_half_wedge hu root)
  have v : 8*rotatingTrajectory (seed u) (u 2) 1=0 := congrFun root 0
  have q : rotatingTrajectory (seed u) (u 2) 3=0 := congrFun root 1
  have angle : rotatingTrajectory (seed u) (u 2) 5-Real.pi/6=0 := congrFun root 2
  have tube : ∀s∈Icc 0 (u 2),rotatingTrajectory (seed u) s∈outerTube := by
    intro s hs
    apply outerTube_of_margin (actual_tube_of_chain broad_trajectory u hu s hs)
    norm_num
  have result := axis_return_evolution (m:=6) (n:=1) (time_positive hu) (by decide) tube
    ((mul_eq_zero.mp v).resolve_left (by norm_num)) q (by
      change ((6:ℕ):ℝ)*(2*rotatingTrajectory (seed u) (u 2) 5)=((1:ℤ):ℝ)*(2*Real.pi)
      rw [sub_eq_zero.mp angle]
      push_cast
      ring)
  apply Geometry.closed_embedding_of_physical_period _ inj
  simpa only [seed,Nat.cast_ofNat,show ∀x : ℝ,6*(2*x)=12*x by intro x;ring] using result.1

end ClosedSimilarity.AxisReturn.Sixfold.Tape
#print axioms ClosedSimilarity.AxisReturn.Sixfold.Tape.sixfold_root_embedding
