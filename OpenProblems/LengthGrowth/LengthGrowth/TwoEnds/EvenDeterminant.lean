import LengthGrowth.TwoEnds.FiniteReduction

/-! # One analytic determinant detects all even-sector obstructions -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Edge

variable {w η : ℝ} {z : ℂ} {K : E →L[ℂ] H}


theorem affine_analytic {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] (x y : Y) :
    AnalyticAt ℂ (fun t : ℂ => t • x - y) z := by
  exact (analyticAt_id.smul analyticAt_const).sub analyticAt_const

theorem pencil_analytic (A : E →L[ℂ] H) (s : Set ℂ) :
    AnalyticOnNhd ℂ (evenPencil A) s := by
  intro z _
  change AnalyticAt ℂ (fun t : ℂ => t • Edge.coord 0 - A) z
  exact affine_analytic _ _

theorem one_even_det (hw : |w| ≤ 1/8) (hK : IsCompactOperator K) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f region ∧
      ∀ z ∈ region, (∃ R, InvPair (evenPencil (farEven w+K) z) R) ↔ f z ≠ 0 := by
  obtain ⟨V,hV,N,he⟩ := small_remainder_of_pos K hK (by norm_num : (0:ℝ)<1/600)
  let U := V.subtypeL
  let A := farEven w + (K - U.comp N)
  have h (z : ℂ) (hz : z ∈ region) : ∃ R, InvPair (evenPencil A z) R := by
    obtain ⟨R,i,_⟩ := uniform_even (le_of_lt (show -(1/4) < z.re from hz)) hw he
    exact ⟨R,i⟩
  obtain ⟨S,hS,i⟩ := inverse_family open_region (pencil_analytic A _) h
  let B := fun z => ContinuousLinearMap.id ℂ V - N.comp ((S z).comp U)
  refine ⟨fun z => LinearMap.det (B z).toLinearMap, analytic_det (A := B) ?_, ?_⟩
  · intro z hz
    let L := (ContinuousLinearMap.compL ℂ V E V N).comp
      ((ContinuousLinearMap.compL ℂ V H E).flip U)
    exact analyticAt_const.sub (lin_analytic L (hS z hz))
  · intro z hz
    rw [show evenPencil (farEven w+K) z = evenPencil A z - U.comp N by
      unfold evenPencil A
      abel]
    exact finite_reduction _ _ (i z hz) U N

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.pencil_analytic
#print axioms LengthGrowth.TwoEnds.one_even_det
