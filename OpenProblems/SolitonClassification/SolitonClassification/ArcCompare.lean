import SolitonClassification.ArcAnchor

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments.Shooting
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable {m : Marked}

def tangential (p : Signature) (t : ℝ) :=
  let z := route p t
  (z .x-p 1*z .y+p 3)*z .tx+(z .y+p 1*z .x+p 4)*z .ty

def normal (p : Signature) (t : ℝ) :=
  let z := route p t
  (-(z .x-p 1*z .y+p 3)*z .ty+(z .y+p 1*z .x+p 4)*z .tx)

def selected (p : Signature) (t : ℝ) :=
  route p t .k ≤ p 2 ∧
    (route p t .k=p 2 → tangential p t ≤ p 3 ∧
      (tangential p t=p 3 → normal p t ≤ p 4))

def stationary (p : Signature) := {s | s∈Icc 0 (p 0) ∧ route p s .v=0}
def inflections (p : Signature) := {s | s∈Icc 0 (p 0) ∧ route p s .k=0}

theorem compare (h : m.Anchored) (s : ℝ) :
    selected m.signature s ↔
      m.curve.k s ≤ m.curve.k 0 ∧
        (m.curve.k s = m.curve.k 0 → m.along s ≤ m.along 0 ∧
          (m.along s = m.along 0 → m.across s ≤ m.across 0)) := by
  unfold selected tangential normal
  rw [from_anchor h,h.drift.1,h.drift.2]
  simp [Marked.signature,Marked.physical,Marked.along,Marked.across,Marked.ax,Marked.ay,
    h.scale]

/-- It suffices to compare at the stationary points in one traversal. -/
theorem select_iff (h : m.Anchored) :
    (∀ s∈stationary m.signature, selected m.signature s) ↔ m.TopAt 0 := by
  refine ⟨fun a => ?_,fun t s _ => (compare h s).mpr (t s)⟩
  obtain ⟨v,r⟩ := m.top_exists
  obtain ⟨t,ht,e⟩ := m.triple_period.exists_mem_Ico₀ m.curve.period_pos v
  symm at e
  have eq : m.curve.k t=m.curve.k v := congrArg Prod.fst e
  have q : m.along t=m.along v := congrArg (fun z => z.2.1) e
  have l : m.across t=m.across v := congrArg (fun z => z.2.2) e
  have w : m.TopAt t := by
    intro s
    rw [eq,q,l]
    exact r s
  have c : t∈stationary m.signature := by
    unfold stationary
    rw [from_anchor h]
    exact ⟨⟨ht.1,ht.2.le⟩,m.top_stationary w⟩
  obtain ⟨k,d⟩ := (compare h t).mp (a t c)
  have K := le_antisymm k (w 0).1
  have U := le_antisymm (d K).1 ((w 0).2 K.symm).1
  have W := le_antisymm ((d K).2 U) (((w 0).2 K.symm).2 U.symm)
  intro s
  rw [←K,←U,←W]
  exact w s

end ClosedSimilarity.ShapeMoments.Shooting
#print axioms ClosedSimilarity.ShapeMoments.Shooting.compare
#print axioms ClosedSimilarity.ShapeMoments.Shooting.select_iff
