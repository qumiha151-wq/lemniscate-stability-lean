import SolitonClassification.Limits.AveragedPhase

/-! # Compactness of all rapidly varying phase data -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Phased

theorem data_p (e : ℝ) : Function.Periodic (data e) cycle := by
  intro x
  simp only [data,M_p x,V_p x,excess_p x]

theorem data_c : Continuous (fun a : ℝ × ℝ => data a.1 a.2) := by
  have h : Continuous excess :=
    continuous_iff_continuousAt.mpr fun x => (excess_d x).continuousAt
  exact continuous_fst.prodMk ((M_c.comp continuous_snd).prodMk
    ((V_c.comp continuous_snd).prodMk (h.comp continuous_snd)))

theorem data_subsequence {e : ℕ → ℝ} (h : Tendsto e atTop (𝓝 0)) (x : ℕ → ℝ) :
    ∃ (φ : ℕ → ℕ) (t : ℝ), StrictMono φ ∧
      Tendsto (fun n => data (e (φ n)) (x (φ n))) atTop (𝓝 (data 0 t)) := by
  choose y i k using fun n => (data_p (e n)).exists_mem_Ico cycle_pos (x n) 0
  simp only [zero_add] at i
  obtain ⟨t,_,φ,j,v⟩ := isCompact_Icc.tendsto_subseq
    (fun n => Ico_subset_Icc_self (i n))
  refine ⟨φ,t,j,?_⟩
  exact ((data_c.tendsto _).comp ((h.comp j.tendsto_atTop).prodMk_nhds v)).congr
    fun n => (k _).symm

end Phased

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Phased.data_subsequence
