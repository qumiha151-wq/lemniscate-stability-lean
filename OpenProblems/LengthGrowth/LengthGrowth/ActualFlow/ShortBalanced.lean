import LengthGrowth.ActualFlow.ShortConcrete
import LengthGrowth.ActualFlow.ShortTailTransfer
import LengthGrowth.ActualFlow.ShortFlux

noncomputable section
open Filter Topology
namespace LengthGrowth.RotatingFront
open Matching Tail

/-- Existence for the spatial problem, with no input table, solution or
spectral data. The two limits use increasing finite intervals. -/
theorem exists_balanced_front :
    ∃ (a : Profile) (r : ℝ),
      Matching.Front a ∧ 0 < a.w ∧ a.w < 1/8 ∧
      |a.p 0 - seedP| < 1/10^13 ∧ |a.w - seedW| < 1/10^13 ∧
      5/2 < r ∧ r < 21/8 ∧
      (∀ s, (a.k s = 0 ↔ s = -r ∨ s = 0 ∨ s = r) ∧ (a.k s = 0 → a.p s ≠ 0)) ∧
      (∀ t, 0 ≤ t → ‖readout (profileState a (48+t))‖ ≤ Short.tube * Real.exp (-t/5)) ∧
      Tendsto (fun s => ∫ x in (0:ℝ)..s, excess (a.k x) (a.F x)) atTop (𝓝 (-a.w)) ∧
      Tendsto (fun s => ∫ x in (-s:ℝ)..s, excess (a.k x) (a.F x)) atTop (𝓝 (-2*a.w)) := by
  obtain ⟨a,v,r,h⟩ := Short.Packed.Table.rotating_front
  have f := h.toFront
  obtain ⟨hw,hw'⟩ := h.frequency_range
  obtain ⟨hp,ho⟩ := h.seed_bounds
  obtain ⟨_,_,_,tail,hr,hr',zeros⟩ := h
  exact ⟨a,r,f,hw,hw',hp,ho,hr,hr',zeros,tail,f.half_excess,f.both_excess⟩

end LengthGrowth.RotatingFront
#print axioms LengthGrowth.RotatingFront.exists_balanced_front
