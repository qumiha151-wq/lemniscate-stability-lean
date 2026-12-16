import SolitonClassification.MomentSymmetry
import SolitonClassification.MomentConstant
import SolitonClassification.MomentProject

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

namespace Images

/-- The image sets alone, with no choice of time-differentiable
similarities or time-differentiable changes of parameter. Even a
sequence of returning shapes suffices. -/
def Returns (Y : Sequence) :=
  ∃ (K : Set ℂ) (a b : ℕ → ℂ), IsCompact K ∧ K.Nontrivial ∧ Copies K Y a b

def Solves (c : ClosedUnitFrenetCurve) := ∃ a b u v, Fits c a b u v

theorem necessary {c : ClosedUnitFrenetCurve} {t : ℕ → ℝ}
    {Y : Sequence} {V : ℝ → ℂ} (h : Instant c t Y V) (q : Returns Y) : Solves c := by
  obtain ⟨K,a,b,k,p,w⟩ := q
  obtain ⟨⟨r,A,B⟩,v,g⟩ := tangent_law h k p w
  change ∀ s, det (tangent c s) (A * pos c s+B) = -r*c.force s at g
  by_cases e : r=0
  · subst r
    simp only [neg_zero,zero_mul] at g
    rcases symmetry_constant g with ⟨rfl,rfl⟩|f
    · change ‖(0:Packet)‖=1 at v
      rw [norm_zero] at v
      exact False.elim (zero_ne_one v)
    · exact constant_profile f
  · exact ⟨_,_,_,_,inferred e g⟩

theorem soliton {c : ClosedUnitFrenetCurve} {t : ℕ → ℝ}
    {Y : Sequence} {V : ℝ → ℂ} (h : Instant c t Y V) (q : Returns Y) :
    ∃ m : Marked, m.curve=c := by
  obtain ⟨a,b,u,v,e⟩ := necessary h q
  exact ⟨⟨c,a,b,u,v,e⟩,rfl⟩

end Images

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.Images.necessary
#print axioms ClosedSimilarity.ShapeMoments.Images.soliton
