import SolitonClassification.Preparation.Witnesses

/-! # Compact quantification over analytic roots -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Preparation

open Polynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P Q R : E → Polynomial ℝ} {x o : E} {t : ℝ} {m n : ℕ}

variable {D : E × ℝ → Prop} {f : E × ℝ → ℝ} {L : Filter E}

theorem compact_handles {K : Set ℝ} (k : IsCompact K)
    (h : ∀ b∈K,∃ V∈𝓝 b,After o (fun x L => ∀ t∈V,Handles D x L t)) :
    After o (fun x L => ∀ t∈K,Handles D x L t) := by
  refine k.induction_on (p:=fun S => After o (fun x L => ∀ t∈S,Handles D x L t))
    ?_ ?_ ?_ ?_
  · exact (after_near (o:=o) (B:=fun _ => True) (Eventually.of_forall fun _ => trivial)).mono
      (fun _ _ _ _ t e => (notMem_empty _ e).elim)
  · exact fun _ _ e b => b.mono fun _ _ _ g _ u => g _ (e u)
  · exact fun _ _ i j => (i.and j).mono fun _ _ _ b t u => u.elim (b.1 t) (b.2 t)
  · intro t e
    obtain ⟨V,i,b⟩ := h t e
    exact ⟨V,mem_nhdsWithin_of_mem_nhds i,b⟩

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

open Polynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P Q R : E → Polynomial ℝ} {x o : E} {t : ℝ} {m n : ℕ}

variable {D : E × ℝ → Prop} {f : E × ℝ → ℝ} {L : Filter E}

omit [NormedSpace ℝ E] [NormedAddCommGroup E] in
theorem decide_fibre {K : Set ℝ} (c : IsCompact K)
    (e : ∀ z,D z → z.2∈K) (h : ∀ t∈K,Handles D x L t) :
    Agrees (fun y => ∃ t,D (y,t)) x L := by
  by_cases a : ∃ t,D (x,t)
  · obtain ⟨t,u⟩ := a
    exact ((h t (e _ u)).1 u).mono fun _ b => iff_of_true ⟨_,u⟩ b
  · have g : ∀ᶠ y in L,∀ t∈K,¬D (y,t) :=
      tube c (fun t k => (h t k).2 fun q => a ⟨t,q⟩)
    exact g.mono fun _ b => iff_of_false a (fun ⟨t,h⟩ => b t (e _ h) h)

theorem compact_projection [FiniteDimensional ℝ E] {K : Set ℝ}
    (c : IsCompact K) (a : ContDiff ℝ ω f) (v : ¬∀ t,f (o,t)=0)
    (e : ∀ z,D z → z.2∈K) (d : ∀ t∈K,Decides (o,t) D) :
    Decides o (fun y => ∃ t,meetsRoot f D (y,t)) :=
  (compact_handles c (fun t h => local_handles a v (d t h))).mono
    fun _ _ _ g => decide_fibre c (fun _ r => e _ r.2) g

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

open Polynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P Q R : E → Polynomial ℝ} {x o : E} {t : ℝ} {m n : ℕ}

variable {D : E × ℝ → Prop} {f : E × ℝ → ℝ} {L : Filter E}

/-- Compact one-variable quantification over roots of a nonflat
analytic function, with arbitrary locally decidable side conditions. -/
theorem decide_hit [FiniteDimensional ℝ E] {a b : ℝ}
    (h : ContDiff ℝ ω f) (k : ¬∀ t,f (o,t)=0)
    (d : ∀ t∈Icc a b,Decides (o,t) D) :
    Decides o (fun x => ∃ t∈Icc a b,f (x,t)=0 ∧ D (x,t)) := by
  have i (t : ℝ) : Decides (o,t) (fun z => z.2∈Icc a b) :=
    (Decides.le (f:=fun _ => a) contDiff_const contDiff_snd).and
      (Decides.le contDiff_snd (contDiff_const (c:=b)))
  have e := compact_projection isCompact_Icc h k
    (D:=fun z => z.2∈Icc a b ∧ D z) (fun _ w => w.1)
    (fun t j => (i t).and (d t j))
  exact e.congr fun _ => exists_congr fun _ => and_left_comm

end ClosedSimilarity.Preparation

#print axioms ClosedSimilarity.Preparation.compact_handles
#print axioms ClosedSimilarity.Preparation.decide_fibre
#print axioms ClosedSimilarity.Preparation.compact_projection
#print axioms ClosedSimilarity.Preparation.decide_hit
