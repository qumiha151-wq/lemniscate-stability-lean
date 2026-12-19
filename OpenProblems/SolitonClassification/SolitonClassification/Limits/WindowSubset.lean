import SolitonClassification.Limits.HalfTurnLaw

/-! # Embed a short half-open segment into a full period from any origin -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem window_subset {Z : Set ℝ} {u s t : ℝ} (i : 0<u) (p : Function.Periodic Z u)
    (j : t≤s+u) (x : ℝ) (f : (Ico x (x+u) ∩ Z).Finite) :
    (Ico s t ∩ Z).ncard≤(Ico x (x+u) ∩ Z).ncard := by
  have r (b : ℝ) (h : b∈Ico s t ∩ Z) : b∈Ico s (s+u) := ⟨h.1.1,h.1.2.trans_le j⟩
  refine ncard_le_ncard_of_injOn (toIcoMod i x) (fun b h => ⟨toIcoMod_mem_Ico i x b,?_⟩) ?_ f
  · have e : Z (toIcoMod i x b)=Z b := (p.zsmul (toIcoDiv i x b)).sub_eq b
    exact Eq.mpr e h.2
  intro b hb c hc e
  have a := congrArg (toIcoMod i s) e
  rwa [toIcoMod_toIcoMod,toIcoMod_toIcoMod,(toIcoMod_eq_self i).mpr (r b hb),
    (toIcoMod_eq_self i).mpr (r c hc)] at a

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.window_subset
