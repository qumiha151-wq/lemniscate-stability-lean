import SolitonClassification.MeromorphicClosedProfile
import SolitonClassification.ContinuationGerms

noncomputable section
open Complex Set
namespace ClosedSimilarity.CurvatureStrip
open MeromorphicCurvature

def strip (H : ℝ) : Set ℂ := {z | |z.im| < H}

theorem isOpen_strip (H : ℝ) : IsOpen (strip H) :=
  isOpen_lt continuous_im.abs continuous_const

theorem strip_convex (H : ℝ) : Convex ℝ (strip H) := by
  have eq : strip H = imCLM ⁻¹' Set.Ioo (-H) H := by
    ext z
    change |z.im|<H ↔ -H<z.im ∧ z.im<H
    exact abs_lt
  rw [eq]
  exact (convex_Ioo _ _).linear_preimage imCLM.toLinearMap

theorem strip_reflect_overlap_convex (H : ℝ) (x : ℂ) :
    Convex ℝ (strip H ∩ reflect x ⁻¹' strip H) := by
  apply (strip_convex H).inter
  have eq : reflect x ⁻¹' strip H = imCLM ⁻¹' Ioo (2*x.im-H) (2*x.im+H) := by
    ext z
    change |(2*x-z).im|<H ↔ 2*x.im-H<z.im ∧ z.im<2*x.im+H
    rw [abs_lt,sub_im,two_mul x,add_im]
    constructor <;> intro q <;> constructor <;> linarith [q.1,q.2]
  rw [eq]
  exact (convex_Ioo _ _).linear_preimage imCLM.toLinearMap

end ClosedSimilarity.CurvatureStrip
