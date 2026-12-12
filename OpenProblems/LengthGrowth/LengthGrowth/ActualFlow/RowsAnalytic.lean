import LengthGrowth.ActualFlow.RowsResolvent
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! Analyticity of an inverse between distinct Banach spaces. Fixing the
inverse at one point reduces the local calculation to analytic inversion
in the Banach algebra of operators on the forcing space. -/

noncomputable section
open Filter Topology
namespace LengthGrowth.RotatingFront.Rows

private theorem affine {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (x y : E) (z : ℂ) : AnalyticAt ℂ (fun w : ℂ => w • x - y) z := by
  exact (analyticAt_id.smul analyticAt_const).sub analyticAt_const

private theorem linear_after {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (L : E →L[ℂ] F) {z : ℂ} {f : ℂ → E}
    (hf : AnalyticAt ℂ f z) : AnalyticAt ℂ (fun w => L (f w)) z :=
  (L.analyticAt _).comp hf

theorem analytic_pencil (A : D →L[ℂ] H) (z : ℂ) : AnalyticAt ℂ (pencil A) z :=
  affine (coordL 0) A z

theorem analytic_resolvent (A : D →L[ℂ] H) (s : Set ℂ) (S : ℂ → H →L[ℂ] D)
    (hs : IsOpen s)
    (hr : ∀ z ∈ s, (pencil A z).comp (S z) = ContinuousLinearMap.id ℂ H)
    (hl : ∀ z ∈ s, (S z).comp (pencil A z) = ContinuousLinearMap.id ℂ D) :
    AnalyticOnNhd ℂ S s := by
  intro z₀ hz₀
  let T : ℂ → H →L[ℂ] H := fun z => (pencil A z).comp (S z₀)
  have ht : AnalyticAt ℂ T z₀ :=
    linear_after (E := D →L[ℂ] H) (F := H →L[ℂ] H)
      ((ContinuousLinearMap.compL ℂ H D H).flip (S z₀))
      (analytic_pencil A z₀)
  have hu : IsUnit (T z₀) := by
    rw [show T z₀ = 1 from hr z₀ hz₀]
    exact isUnit_one
  have hi : AnalyticAt ℂ Ring.inverse (T z₀) := analyticOnNhd_inverse (T z₀) hu
  have hlocal : AnalyticAt ℂ (fun z => (S z₀).comp (Ring.inverse (T z))) z₀ :=
    linear_after (E := H →L[ℂ] H) (F := H →L[ℂ] D)
      (ContinuousLinearMap.compL ℂ H H D (S z₀)) (hi.comp ht)
  apply hlocal.congr
  have hunits : ∀ᶠ z in 𝓝 z₀, IsUnit (T z) :=
    ht.continuousAt (Units.isOpen.mem_nhds hu)
  filter_upwards [hs.mem_nhds hz₀, hunits] with z hz h
  apply ContinuousLinearMap.ext
  intro v
  have e : pencil A z (S z₀ (Ring.inverse (T z) v)) = v :=
    DFunLike.congr_fun (Ring.mul_inverse_cancel (T z) h) v
  have back (d : D) : S z (pencil A z d) = d := DFunLike.congr_fun (hl z hz) d
  exact (back _).symm.trans (congrArg (S z) e)

#print axioms analytic_pencil
#print axioms analytic_resolvent

end LengthGrowth.RotatingFront.Rows
