import SolitonClassification.Cycles.SmoothDisplacement

/-! # Recover a true short trajectory without a quotient at zero -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Cycles
open Reflection SlowStress Mirror
namespace Discrete

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {P V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace E]
    {F : P × E → V} {U : Set (P × E)} {b : Sampler V E}
    {p : P} {x : E}

def flow (H : Start P E → E) (t : ℝ) (p : P) (x : E) := x+t • H ((t,p),x)

def drive (F : P × E → V) (t : ℝ) (v : P × E) := t • F v

omit [CompleteSpace E] in
theorem drive_smooth (s : ContDiffOn ℝ ∞ F U) (t : ℝ) : ContDiffOn ℝ ∞ (drive F t) U :=
  contDiffOn_const.smul s

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem ScaledPath.unscale {t : ℝ} {z : ℝ → E} (v : ScaledPath b F U ((t,p),x) z) :
    b.Solves (drive F t) U ⊤ p x (fun u => x+t • z u) := by
  refine ⟨by simp [v.init],v.domain,fun r h => ?_⟩
  rw [drive,map_smul]
  exact ((v.derivative r h).const_smul t).const_add x

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem Gives.solution {H : Start P E → E} {t : ℝ} (v : Gives b F U H ((t,p),x)) :
    ∃ z, b.Solves (drive F t) U ⊤ p x z ∧ z 1=flow H t p x := by
  obtain ⟨z,h,m⟩ := v
  exact ⟨_,h.unscale,by rw [flow,m]⟩

theorem Gives.endpoint {H : Start P E → E} {t : ℝ} (v : Gives b F U H ((t,p),x))
    (i : IsOpen U) (s : ContDiffOn ℝ ∞ F U)
    {z : ℝ → E} (l : b.Solves (drive F t) U ⊤ p x z) : z 1=flow H t p x := by
  obtain ⟨y,a,d⟩ := v.solution
  exact (l.unique a i (drive_smooth s t) (right_mem_Icc.mpr zero_le_one)).trans d

end Discrete

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.Discrete.Gives.endpoint
