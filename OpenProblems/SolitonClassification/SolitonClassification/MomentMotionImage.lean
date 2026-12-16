import SolitonClassification.MomentMotionEvolution
import Mathlib.Analysis.Convex.Hull

namespace ClosedSimilarity.ShapeMoments.Motion
noncomputable section
open SolitonClassification.Rotating
open Real Set NormalEvolution
set_option backward.isDefEq.respectTransparency false

def planarSimilarity (r θ : ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun z := (r*(cos θ*z.1-sin θ*z.2),r*(sin θ*z.1+cos θ*z.2))
  map_add' x y := by ext <;> dsimp <;> ring
  map_smul' c x := by ext <;> dsimp <;> ring

def initialImage (P : Seed) := range (fun s => (P.I.x s,P.I.y s))
def sliceImage (P : Seed) (t : ℝ) := range (fun s => (normalX P t s,normalY P t s))

/-- Exact equality of images, since the smooth reparametrization is onto. -/
theorem physical_image_eq (P : Seed) (t : ℝ) :
    sliceImage P t=planarSimilarity (dilationScale t) (P.b*logClock t) '' initialImage P := by
  ext z
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨_,⟨normalParameter P (logClock t) s,rfl⟩,rfl⟩
  · rintro ⟨_,⟨s,rfl⟩,rfl⟩
    obtain ⟨v,hv⟩ := (scalarFlow_bijective (physicalField P) (logClock t)).surjective s
    change normalParameter P (logClock t) v=s at hv
    refine ⟨v,?_⟩
    change (_,_)=(dilationScale t*(cos (P.b*logClock t)*P.I.x s-sin (P.b*logClock t)*P.I.y s),
      dilationScale t*(sin (P.b*logClock t)*P.I.x s+cos (P.b*logClock t)*P.I.y s))
    dsimp only [normalX,normalY,normalLogX,normalLogY,dilationScale]
    rw [hv]

end
end ClosedSimilarity.ShapeMoments.Motion
#print axioms ClosedSimilarity.ShapeMoments.Motion.physical_image_eq
