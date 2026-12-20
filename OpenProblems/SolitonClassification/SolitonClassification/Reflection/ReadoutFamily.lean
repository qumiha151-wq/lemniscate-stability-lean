import SolitonClassification.Reflection.ExactTurn

/-! # Smoothness of the complete endpoint readout on the first graph -/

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

def ends (g : Heights) (Z : Pieces) (t : ℝ) := assemble (g t,sectionAt 1 (Z t))

theorem ends_apply (g : Heights) (Z : Pieces) (t : ℝ) (n : Index) :
    ends g Z t n=(g t n,slice (Z t) n 1) := by
  rw [slice,clip_one];rfl

variable {g : Heights} {Z : Pieces} {N : ℕ} {t a : ℝ}

theorem Section.ends_top (p : Section g Z N t) :
    ends g Z t ⊤=fromEllipse t := by rw [ends_apply,p.graph,p.end_top];rfl

theorem Section.ends_cd (p : Section g Z N t) :
    ContDiffAt ℝ ∞ (ends g Z) t :=
  (assemble (X:=Index) (P:=ℝ) (E:=State)).contDiff.contDiffAt.comp t
    (p.height.prodMk ((sectionAt (E:=State) 1).contDiff.contDiffAt.comp t p.smooth))

theorem readout_smooth (p : ∀ᶠ t in 𝓝 a, Section g Z N t) :
    ∃ (M : ℕ) (R : ℝ → Data (End × ℝ)), ∀ᶠ t in 𝓝 a, ContDiffAt ℝ ∞ R t ∧
      ∀ n : Index, (M:Index)≤n → R t n=readout (ends g Z t n) n := by
  have b := p.mono fun _ j => j.ends_cd
  have u : ∀ᶠ v in 𝓝 (ends g Z a ⊤), ContDiffAt ℝ ∞ realSeries v ∧ True := by
    have k : 0<(ends g Z a ⊤).2.2.1.1 := by
      rw [p.self_of_nhds.ends_top];exact sq_pos_of_pos p.self_of_nhds.ratio.1
    filter_upwards [(continuous_snd.snd.fst.fst.tendsto _).eventually (lt_mem_nhds k)] with v h
    exact ⟨realSeries_cd h,trivial⟩
  obtain ⟨M,r,w⟩ := substitute_data (p:=fun _ => True) b u
  refine ⟨M,fun t => assemble (ends g Z t,r t),?_⟩
  filter_upwards [b,w] with t y v
  refine ⟨(assemble (X:=Index) (P:=End) (E:=ℝ)).contDiff.contDiffAt.comp t
    (y.prodMk v.1),fun n h => ?_⟩
  rw [assemble_apply,(v.2 n h).1];rfl

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.readout_smooth
