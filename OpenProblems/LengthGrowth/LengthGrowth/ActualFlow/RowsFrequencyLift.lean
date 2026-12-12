import LengthGrowth.ActualFlow.RowsFrequencies
import LengthGrowth.ActualFlow.RowsHilbert
import LengthGrowth.ActualFlow.RowsMultiplier

noncomputable section
open MeasureTheory
namespace LengthGrowth.RotatingFront.Rows

abbrev Time (E : Type) [NormedAddCommGroup E] := Lp E 2 (volume : Measure ℝ)

/-- Apply the uniformly bounded inverse at each frequency, then pack
the graph in the Hilbert product. No Fourier inversion is used here. -/
theorem frequency_lift {A : D →L[ℂ] H} {η : ℝ} (h : GoodLine A η) :
    ∃ T : Time H →L[ℂ] Time HD, ∀ f : Time H, ∀ᵐ ξ ∂(volume : Measure ℝ),
      pencil A (freq η ξ) (hilbertJet.symm (T f ξ)) = f ξ := by
  obtain ⟨S,C,hC,hS,hs⟩ := frequencies h
  obtain ⟨R,_,hr⟩ := multiplier hS hC.le (fun ξ => (hs ξ).2.1)
  let J := hilbertJet.toContinuousLinearMap
  refine ⟨(J.compLpL 2 volume).comp R,?_⟩
  intro f
  filter_upwards [hr f,J.coeFn_compLp (R f)] with ξ hξ hj
  change pencil A (freq η ξ) (hilbertJet.symm (J.compLp (R f) ξ)) = _
  rw [hj,hξ]
  change pencil A (freq η ξ) (hilbertJet.symm (hilbertJet (S ξ (f ξ)))) = _
  rw [hilbertJet.symm_apply_apply]
  exact DFunLike.congr_fun (hs ξ).1.1 (f ξ)

end LengthGrowth.RotatingFront.Rows
#print axioms LengthGrowth.RotatingFront.Rows.frequency_lift
