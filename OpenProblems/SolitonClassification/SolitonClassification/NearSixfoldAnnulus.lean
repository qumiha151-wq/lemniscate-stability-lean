import SolitonClassification.NearSixfoldFamilies
import SolitonClassification.RationalSeamMotion
import SolitonClassification.IrrationalSeamAnnulus
import SolitonClassification.NearSixfoldRadius
import SolitonClassification.DistinctMirrorRadii

noncomputable section
open Set Complex ClosedSimilarity.SixfoldSector ClosedSimilarity.SeamAnnulus
namespace ClosedSimilarity.AxisReturn.Sixfold.Tape

/-- For each irrational angle on the actual shooting branch the full physical
image is dense in the annulus swept out by the radii of its first half-arc. -/
theorem irrational_seam_branch_annulus (θ : SeamInterval) (irr : Irrational (θ.1/Real.pi)) :
    let u:=seamBranch θ
    ∃s∈Icc 0 (u 2),∃t∈Icc 0 (u 2), ‖Geometry.plotted u s‖≤‖Geometry.plotted u t‖ ∧
      closure (range (Geometry.plotted u))=annulus ‖Geometry.plotted u s‖ ‖Geometry.plotted u t‖ := by
  let u:=seamBranch θ
  have hu:=seamBranch_spec θ
  apply irrational_half_arc_annulus (γ:=2*θ.1) (time_positive hu.1)
  · intro s
    simpa using plotted_int_shift hu.1 hu.2.1 1 s
  · intro s
    rw [Geometry.plotted_reflect]
    simp
  · rwa [show 2*θ.1/(2*Real.pi)=θ.1/Real.pi by field_simp]
  · exact (plotted_continuous u).continuousOn

theorem irrational_annulus_seam_radii (θ : SeamInterval) (irr : Irrational (θ.1/Real.pi)) :
    let u:=seamBranch θ
    closure (range (Geometry.plotted u)) =
      annulus ‖Geometry.plotted u (u 2)‖ ‖Geometry.plotted u 0‖ := by
  let u:=seamBranch θ
  let z:=Geometry.plotted u
  have hu:=seamBranch_spec θ
  have pos : 0<u 2 := time_positive hu.1
  have step (s : ℝ) : z (s+2*u 2)=phase (2*θ.val)*z s := by
    simpa [z,u] using plotted_int_shift hu.1 hu.2.1 1 s
  have ref (s : ℝ) : ‖z (-s)‖=‖z s‖ := by dsimp only [z];rw [Geometry.plotted_reflect];simp
  have zero : (0:ℝ)∈Icc 0 (u 2) := ⟨le_rfl,pos.le⟩
  have last : u 2∈Icc 0 (u 2) := ⟨pos.le,le_rfl⟩
  have anti : AntitoneOn (fun s=>‖z s‖) (Icc 0 (u 2)) := by
    intro a ha b hb le
    have m:=(radial_decrease hu.1 hu.2.1).antitoneOn ha hb le
    have sa : ‖z a‖^2=squaredRadius u a := plotted_norm_squared u a
    have sb : ‖z b‖^2=squaredRadius u b := plotted_norm_squared u b
    nlinarith only [m,sa,sb,norm_nonneg (z a),norm_nonneg (z b)]
  apply closure_eq_annulus_of_irrational_seam step
      (show Irrational ((2*θ.val)/(2*Real.pi)) by rwa [show 2*θ.val/(2*Real.pi)=θ.val/Real.pi by field_simp])
  · apply full_radial_bounds pos step ref
    intro t ht
    exact ⟨anti ht last ht.2,anti zero ht ht.1⟩
  · intro r hr
    obtain ⟨s,_,eq⟩:=isPreconnected_Icc.intermediate_value last zero
      (plotted_continuous u).norm.continuousOn hr
    exact ⟨s,eq⟩

end ClosedSimilarity.AxisReturn.Sixfold.Tape
#print axioms ClosedSimilarity.AxisReturn.Sixfold.Tape.irrational_seam_branch_annulus
#print axioms ClosedSimilarity.AxisReturn.Sixfold.Tape.irrational_annulus_seam_radii
