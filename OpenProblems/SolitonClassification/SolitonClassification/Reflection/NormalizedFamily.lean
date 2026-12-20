import SolitonClassification.Reflection.ReadoutFamily

/-! # Constructing the smooth renormalized angle on a common tail -/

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

variable {g : Heights} {Z : Pieces} {N : ℕ} {a t : ℝ}

theorem normalization (p : ∀ᶠ t in 𝓝 a, Section g Z N t) :
    ∃ (M : ℕ) (A : Heights), ∀ᶠ t in 𝓝 a, ContDiffAt ℝ ∞ A t ∧
      ∀ n : Index, (M:Index)≤n →
        A t n=normalized (readout (ends g Z t n) n) ∧
          0<divFactor (readout (ends g Z t n) n) := by
  obtain ⟨L,R,v⟩ := readout_smooth p
  have h : R a ⊤=fromSeries a := by
    rw [v.self_of_nhds.2 ⊤ le_top,p.self_of_nhds.ends_top];rfl
  have i : 0<divFactor (R a ⊤) := by rw [h];exact divFactor_pos p.self_of_nhds.ratio
  have k : ∀ᶠ u in 𝓝 (R a ⊤), ContDiffAt ℝ ∞ normalized u ∧ 0<divFactor u := by
    filter_upwards [(divFactor_cd.continuous.tendsto _).eventually (lt_mem_nhds i)] with u b
    exact ⟨normalized_cd b,b⟩
  obtain ⟨M,A,u⟩ := substitute (p:=fun u => 0<divFactor u) (v.mono fun _ l => l.1) k
  refine ⟨max M L,A,?_⟩
  filter_upwards [v,u] with t e o
  refine ⟨o.1,fun n r => ?_⟩
  obtain ⟨f,y⟩ := beyond r
  rw [←e.2 n y]
  exact o.2 n f

structure Turning (g : Heights) (Z : Pieces) (A : Heights) (N : ℕ) (t : ℝ) : Prop where
  arcs : Section g Z N t
  smooth : ContDiffAt ℝ ∞ A t
  limit : A t ⊤=angle t
  formula : ∀ j : ℕ, N≤j → A t j=j^2*delta (slice (Z t) j 1)

theorem turn_family {a : ℝ} (i : a∈Ioo (0:ℝ) 1) :
    ∃ (N : ℕ) (g : Heights) (Z : Pieces) (A : Heights), 0<N ∧
      ∀ᶠ t in 𝓝 a, Turning g Z A N t := by
  obtain ⟨N,g,Z,v⟩ := sections i
  obtain ⟨M,A,u⟩ := normalization v
  let K := max 1 (max M N)
  have d : 0<K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have k : N≤K := (le_max_right M N).trans (le_max_right _ _)
  refine ⟨K,g,Z,A,d,?_⟩
  filter_upwards [v,u] with t h p
  have s : Section g Z K t :=
    ⟨h.ratio,h.height,h.graph,h.smooth,fun n r => h.arc n
      (le_trans (by exact_mod_cast k) r)⟩
  refine ⟨s,p.1,?_,fun j y => ?_⟩
  · rw [(p.2 ⊤ le_top).1,h.ends_top]
    exact normalized_top h.ratio
  have r : M≤j := (le_max_left M N).trans ((le_max_right _ _).trans y)
  have q := p.2 j (by exact_mod_cast r)
  rw [ends_apply] at q
  exact q.1.trans ((s.arc j (by exact_mod_cast y)).turn (d.trans_le y) q.2)

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.turn_family
