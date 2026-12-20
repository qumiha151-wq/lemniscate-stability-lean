import LengthGrowth.TwoEnds.EvenDeterminant

/-! # Finitely many even obstructions and analytic inversion away from them -/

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


theorem even_spectrum (hw : |w| ≤ 1/8) (hK : IsCompactOperator K) (h : LowerOrder K) :
    ∃ (b : Set ℂ) (S : ℂ → H →L[ℂ] E), b.Finite ∧
      ∀ z : ℂ, -(1/8) ≤ z.re → z ∉ b →
        AnalyticAt ℂ S z ∧ InvPair (evenPencil (farEven w+K) z) (S z) := by
  obtain ⟨f,hf,i⟩ := one_even_det hw hK
  obtain ⟨r,d,g⟩ := high_even hw h
  have j (z : ℂ) (a : -(1/4) < z.re) (l : r ≤ ‖z‖) : f z ≠ 0 := by
    obtain ⟨R,e,_⟩ := g z a.le l
    exact (i z a).mp ⟨R,e⟩
  let s := {z ∈ region | f z ≠ 0}
  have o : IsOpen s := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro z ⟨a,b⟩
    exact inter_mem (open_region.mem_nhds a) ((hf z a).continuousAt.eventually_ne b)
  obtain ⟨S,a,e⟩ := inverse_family o (pencil_analytic (farEven w+K) _)
    (fun z hz => (i z hz.1).mpr hz.2)
  refine ⟨_,S,finite_zeros hf d j,fun z hz l => ?_⟩
  have v : z ∈ s := ⟨show -(1/4) < z.re by linarith,fun p => l ⟨hz,p⟩⟩
  exact ⟨a z v,e z v⟩

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.even_spectrum
