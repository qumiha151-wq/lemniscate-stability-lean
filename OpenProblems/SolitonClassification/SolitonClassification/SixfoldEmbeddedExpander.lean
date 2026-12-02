import SolitonClassification.SixfoldEmbeddedEvolution
import SolitonClassification.SixfoldPhysicalInflections
import SolitonClassification.SixfoldClosedExpander

noncomputable section
open Set SolitonClassification.Rotating SolitonClassification.Rotating.NormalEvolution
namespace ClosedSimilarity.AxisReturn.Sixfold.Tape

/-- The unique root of the checked shooting box gives an embedded periodic
profile in the original physical coordinates, with a sign-changing curvature
and the actual free elastic evolution through this same profile. -/
theorem exists_sixfold_embedded_expander :
    ∃u∈box,residual (Real.pi/6) u=0 ∧ (∀w∈box,residual (Real.pi/6) w=0 → w=u) ∧
      0<rotatingK (seed u) 0 ∧ rotatingK (seed u) (u 2)<0 ∧
      IsClosedRotatingProfile (seed u) (12*u 2) ∧ (∫s in 0..(12*u 2),rotatingK (seed u) s)=2*Real.pi ∧
      {s : ℝ | s∈Ico 0 (12*u 2) ∧ rotatingK (seed u) s=0}.ncard=12 ∧
      (∀s∈Ico 0 (12*u 2),rotatingK (seed u) s=0 → deriv (rotatingK (seed u)) s≠0) ∧
      ∃g : AddCircle (12*u 2) → ℝ×ℝ, Topology.IsClosedEmbedding g ∧
      (∀s : ℝ,g (s:AddCircle (12*u 2))=(rotatingX (seed u) s,rotatingY (seed u) s)) ∧
      ∃X Y : ℝ → ℝ → ℝ,IsPureNormalElasticEvolution (12*u 2) X Y ∧
        (∀s,X 0 s=rotatingX (seed u) s ∧ Y 0 s=rotatingY (seed u) s) ∧
        (∀t,(∫s in 0..(12*u 2),curveSpeed (X t) (Y t) s)=dilationScale t*(12*u 2)) ∧
        ∀t,∃G : AddCircle (12*u 2) → ℝ×ℝ, Topology.IsClosedEmbedding G ∧
          (∀s : ℝ,G (s:AddCircle (12*u 2))=(X t s,Y t s)) ∧
          range G=(fun p : ℝ×ℝ => (dilationScale t*p.1,dilationScale t*p.2)) '' range g := by
  obtain ⟨u,hu,root,unique,k0,k1,closed,turn,_⟩:=exists_sixfold_expander
  obtain ⟨count,simple⟩:=sixfold_twelve_inflections hu root
  obtain ⟨g,embed,initial⟩:=sixfold_root_embedding hu root
  exact ⟨u,hu,root,unique,k0,k1,closed,turn,count,simple,g,embed,initial,
    normalX _ _ closed,normalY _ _ closed,normalEvolution_is_pure_normal _ _ closed,
    fun s=>⟨normalX_initial _ _ closed s,normalY_initial _ _ closed s⟩,normal_length _ _ closed,
    Geometry.homothetic_embedding_at_time closed (by rfl) embed initial⟩

end ClosedSimilarity.AxisReturn.Sixfold.Tape
#print axioms ClosedSimilarity.AxisReturn.Sixfold.Tape.exists_sixfold_embedded_expander
