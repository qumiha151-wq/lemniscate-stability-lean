import SolitonClassification.Gap.BlowupCoordinates

/-! # Extraction and stability under arbitrary cofinal reindexing -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
open Branch
namespace Selected
open SlowStress
namespace Gap

open Exponential

theorem spot_exists (s : ℕ → Support) (t : ℕ → ℝ) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ Nonempty (Spot (s ∘ φ) (t ∘ φ)) := by
  let K := Icc (0:ℝ) 1
  let U := 2*Circuit.universal
  let L := Icc (-U) U
  let z : ℕ → ℝ × ℝ × ℝ × ℝ := fun n =>
    ((s n).rad (t n),(s n).q (t n),(s n).rX (t n),(s n).rY (t n))
  have h : IsCompact (K ×ˢ (K ×ˢ (L ×ˢ L))) :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have f (n) : z n∈K ×ˢ (K ×ˢ (L ×ˢ L)) :=
    ⟨⟨((s n).rp _).le,(s n).high _⟩,⟨((s n).qp _).le,(s n).q_le _⟩,
      abs_le.mp ((s n).active _).1,abs_le.mp ((s n).active _).2⟩
  obtain ⟨⟨R,Q,X,Y⟩,_,φ,a,b⟩ := h.tendsto_subseq f
  exact ⟨φ,a.tendsto_atTop,⟨⟨R,Q,X,Y,b.fst_nhds,b.snd_nhds.fst_nhds,b.snd_nhds.snd_nhds.fst_nhds,b.snd_nhds.snd_nhds.snd_nhds⟩⟩⟩

theorem Regime.reindex {s : ℕ → Support} (a : Regime s) {φ : ℕ → ℕ}
    (h : Tendsto φ atTop atTop) : Regime (s ∘ φ) := by
  obtain ⟨C,b⟩ := a.bounded
  exact ⟨⟨fun _ => a.step.pos _,a.step.thin.comp h,a.step.scale.comp h⟩,
    fun _ => a.directed _,C,fun _ => b _⟩

theorem Aligned.reindex {s : ℕ → Support} {k : ℝ} (a : Aligned s k) {φ : ℕ → ℕ}
    (h : Tendsto φ atTop atTop) : Aligned (s ∘ φ) k :=
  ⟨a.toRegime.reindex h,a.square,a.base.comp h⟩

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.spot_exists
#print axioms ClosedSimilarity.Limits.Selected.Gap.Aligned.reindex
