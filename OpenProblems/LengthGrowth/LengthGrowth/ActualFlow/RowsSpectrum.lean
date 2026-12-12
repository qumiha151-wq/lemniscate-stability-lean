import LengthGrowth.ActualFlow.RowsReduction
import LengthGrowth.ActualFlow.RowsZeros
noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows

set_option maxHeartbeats 800000

def exceptional (A : D →L[ℂ] H) : Set ℂ :=
  {z : ℂ | -(1/8) ≤ z.re ∧ ¬ ∃ R : H →L[ℂ] D, Inverts (pencil A z) R}

theorem finite_exceptional {K : D →L[ℂ] H} (hK : IsCompactOperator K)
    (hk : OrderTwo K) {w : ℝ} (hw : |w| ≤ 1/8) : (exceptional (farL w + K)).Finite := by
  obtain ⟨f,hf,he⟩ := one_determinant hK hw
  obtain ⟨r,hr,hs⟩ := high_frequency hk hw
  have hn (z : ℂ) (hz : -(1/4) < z.re) (h : r ≤ ‖z‖) : f z ≠ 0 := by
    obtain ⟨S,hi,_⟩ := hs z hz.le h
    exact (he z hz).mp ⟨S,hi⟩
  apply (finite_zeros hf hr hn).subset
  intro z hz
  exact ⟨hz.1,Classical.byContradiction fun h => hz.2 ((he z (lt_of_lt_of_le (by norm_num) hz.1)).mpr h)⟩

theorem open_regular {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f region) :
    IsOpen (region ∩ {z : ℂ | f z ≠ 0}) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  exact inter_mem (open_region.mem_nhds hz.1) ((hf z hz.1).continuousAt.eventually_ne hz.2)

theorem regular_family {K : D →L[ℂ] H} (hK : IsCompactOperator K)
    {w : ℝ} (hw : |w| ≤ 1/8) :
    ∃ S : ℂ → H →L[ℂ] D, ∀ z : ℂ, -(1/8) ≤ z.re → z ∉ exceptional (farL w + K) →
      AnalyticAt ℂ S z ∧ Inverts (pencil (farL w + K) z) (S z) := by
  obtain ⟨f,hf,he⟩ := one_determinant hK hw
  obtain ⟨S,hS,hi⟩ := analytic_family (A := farL w + K) (open_regular hf)
    (fun z hz => (he z hz.1).mpr hz.2)
  refine ⟨S,fun z hz hh => ?_⟩
  have hr : z ∈ region := lt_of_lt_of_le (by norm_num) hz
  have hn : f z ≠ 0 := (he z hr).mp (Classical.byContradiction fun h => hh ⟨hz,h⟩)
  exact ⟨hS z ⟨hr,hn⟩,hi z ⟨hr,hn⟩⟩

theorem inverse_unique {L : D →L[ℂ] H} {R S : H →L[ℂ] D}
    (h : Inverts L R) (k : Inverts L S) : R = S := by
  apply ContinuousLinearMap.ext
  intro x
  have e : L (S x) = x := DFunLike.congr_fun k.1 x
  have a : R (L (S x)) = S x := DFunLike.congr_fun h.2 _
  exact (congrArg R e).symm.trans a

end LengthGrowth.RotatingFront.Rows

#print axioms LengthGrowth.RotatingFront.Rows.finite_exceptional
#print axioms LengthGrowth.RotatingFront.Rows.regular_family
