import SolitonClassification.Reflection.ReferenceFlight

/-! # Exact five-coordinate flights with a common smooth neighborhood -/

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

abbrev Flights := ℝ × ℝ → Path State

def Flight (v : ℝ × ℝ) (n : Index) (z : ℝ → State) :=
  readFive.Solves field region n (scales v n) (initial v.1) z

theorem Flight.limit {v : ℝ × ℝ} {z : ℝ → State} (h : Flight v ⊤ z) (i : 0<v.1) :
    EqOn z (reference v.1 v.2) (Icc 0 1) := by
  rw [Flight,scales_zero] at h
  exact unique_reference i h

theorem Flight.endpoint {v : ℝ × ℝ} {z : ℝ → State} (h : Flight v ⊤ z) (i : 0<v.1) :
    z 1=orbit v.1 v.2 := by
  simpa only [reference,mul_one] using h.limit i (right_mem_Icc.mpr zero_le_one)

def Running (N : ℕ) (S : Flights) (v : ℝ × ℝ) :=
  0<v.1 ∧ ContDiffAt ℝ ∞ S v ∧
  ∀ n : Index, (N:Index)≤n → Flight v n (slice (S v) n)

theorem flights {t : ℝ} (d : 0<t) (H : ℝ) :
    ∃ (N : ℕ) (S : Flights), ∀ᶠ v in 𝓝 (t,H), Running N S v := by
  have e : readFive.Solves field region ⊤ (scales (t,H) ⊤) (seeds (t,H) ⊤)
      (reference t H) := by
    rw [scales_zero]
    exact reference_solves d H
  obtain ⟨N,S,_,k⟩ := e.averaging (q:=scales) (x:=seeds) (a:=(t,H)) region_open field_cd
    (Eventually.of_forall fun _ => scales_cd.contDiffAt)
    (Eventually.of_forall fun _ => seeds_cd.contDiffAt)
  refine ⟨N,S,?_⟩
  filter_upwards [k,(continuous_fst.tendsto (t,H)).eventually (lt_mem_nhds d)]
    with v h i
  exact ⟨i,h.1,h.2⟩

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.flights
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Flight.endpoint
