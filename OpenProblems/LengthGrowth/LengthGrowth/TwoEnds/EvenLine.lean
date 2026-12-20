import LengthGrowth.TwoEnds.EvenSpectrum

/-! # A uniform family on each admissible vertical line and the even time solver -/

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


def EvenLine (A : E →L[ℂ] H) (η : ℝ) : Prop :=
  ∃ S : ℝ → H →L[ℂ] E, Continuous S ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ ξ, ‖S ξ‖ ≤ C ∧ InvPair (evenPencil A (freq η ξ)) (S ξ)

theorem even_line_of_analytic (hw : |w| ≤ 1/8) (h : LowerOrder K)
    {S : ℂ → H →L[ℂ] E} (hη : η < 1/8)
    (a : ∀ z : ℂ, z.re = -η → AnalyticAt ℂ S z ∧ InvPair (evenPencil (farEven w+K) z) (S z)) :
    EvenLine (farEven w+K) η := by
  obtain ⟨r,_,g⟩ := high_even hw h
  let s := Metric.closedBall (0:ℂ) r ∩ {z : ℂ | z.re = -η}
  have hc : IsCompact s := (isCompact_closedBall _ _).inter_right
    (isClosed_eq Complex.continuous_re continuous_const)
  have ht : ContinuousOn S s := fun z hz => (a z hz.2).1.continuousAt.continuousWithinAt
  obtain ⟨C,b⟩ := hc.exists_bound_of_continuousOn (f := S) ht
  refine ⟨S ∘ freq η, continuous_iff_continuousAt.mpr (fun ξ =>
    (a _ (freq_re η ξ)).1.continuousAt.comp (freq_continuous η).continuousAt),
    max 1500 C,le_trans (by norm_num) (le_max_left _ _),fun ξ => ⟨?_,(a _ (freq_re η ξ)).2⟩⟩
  let z := freq η ξ
  have hz : z.re = -η := freq_re η ξ
  change ‖S z‖ ≤ _
  rcases le_total ‖z‖ r with l|l
  · exact (b z ⟨by simpa using l,hz⟩).trans (le_max_right _ _)
  · obtain ⟨R,i,t⟩ := g z (by linarith) l
    rw [InvPair.eq (a z hz).2 i]
    exact t.trans (le_max_left _ _)

theorem EvenLine.solve {A : E →L[ℂ] H} (l : EvenLine A η)
    (r : ∀ d, realH (A d) = A (realE d)) : Solves A η := by
  obtain ⟨S,c,C,d,b⟩ := l
  obtain ⟨T,t⟩ := evolution_of_bound evenDomain even_closed A η S c d
    (fun ξ => (b ξ).1) (fun ξ f => DFunLike.congr_fun (b ξ).2.1 f)
  exact Edge.solve A η realE realE_val r T t

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.even_line_of_analytic
#print axioms LengthGrowth.TwoEnds.EvenLine.solve
