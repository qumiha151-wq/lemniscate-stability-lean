import SolitonClassification.Reflection.ReflectionPieces

/-! # Exact limiting values along the smooth graph -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

variable {g : Heights} {Z : Pieces} {N : ℕ} {t : ℝ}

namespace Section
variable (p : Section g Z N t)
include p

theorem top :
    EqOn (slice (Z t) ⊤) (reference t (quarterMass t)) (Icc 0 1) := by
  have k := (p.arc ⊤ le_top).solves
  rw [p.graph] at k
  exact k.limit p.ratio.1

theorem end_top : slice (Z t) ⊤ 1=far t := by
  rw [p.top (right_mem_Icc.mpr zero_le_one),reference,mul_one,orbit_quarter p.ratio.1]

theorem endpoint (c : State →L[ℝ] ℝ) : last c (Z t) ⊤=c (far t) := by
  rw [last_eq,p.end_top]

theorem endpoint_cd (c : State →L[ℝ] ℝ) :
    ContDiffAt ℝ ∞ (fun u => last c (Z u)) t :=
  (last c).contDiff.contDiffAt.comp _ p.smooth

theorem converges :
    Tendsto (fun j : ℕ => g t j) atTop (𝓝 (quarterMass t)) ∧
    Tendsto (fun j : ℕ => slice (Z t) j 1) atTop (𝓝 (far t)) := by
  constructor
  · rw [←p.graph]
    exact ((g t).continuous.tendsto _).comp ENat.tendsto_natCast_nhds_top
  rw [←p.end_top]
  exact ((Z t).continuous.tendsto _).comp
    (ENat.tendsto_natCast_nhds_top.prodMk_nhds tendsto_const_nhds)

end Section

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Section.top
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Section.converges
