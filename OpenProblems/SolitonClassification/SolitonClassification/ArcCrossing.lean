import SolitonClassification.ArcDouble

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments.Shooting
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable {z : ℝ → ℂ} {a L : ℝ}

/-- Count ordered pairs of labels, discounting exact retracings of
the same branch. The ambient analytic curve need not be periodic. -/
def crossings (z : ℝ → ℂ) (L : ℝ) :=
  {p : ℝ × ℝ | p.1∈Icc 0 L ∧ p.2∈Icc 0 L ∧ z p.1=z p.2 ∧
    ¬Function.Periodic z (p.1-p.2)}

theorem finite_crossings (d : Regular z a) (L : ℝ) : (crossings z L).Finite := by
  by_contra h
  let e := Set.Infinite.natEmbedding _ h
  let x (n : ℕ) : ℝ × ℝ := (e n).val
  obtain ⟨p,_,φ,k,u⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq
    (x:=x) (fun n => ⟨(e n).property.1,(e n).property.2.1⟩)
  have i : Function.Injective (x ∘ φ) := by
    intro n m f
    exact k.injective (e.injective (Subtype.ext f))
  have g := eventual_repeat d (continuous_fst.continuousAt.tendsto.comp u)
    (continuous_snd.continuousAt.tendsto.comp u) (fun n => (e (φ n)).property.2.2.1) i
  obtain ⟨n,b⟩ := g.exists
  exact (e (φ n)).property.2.2.2 b

def pairs (z : ℝ → ℂ) (L : ℝ) :=
  {p : ℝ × ℝ | p.1∈Ico 0 L ∧ p.2∈Ico 0 L ∧ z p.1=z p.2 ∧ p.1≠p.2}

theorem finite_pairs (d : Regular z a)
    (h : ∀ t, 0<t → Function.Periodic z t → L≤t) :
    (pairs z L).Finite := by
  refine (finite_crossings d L).subset ?_
  rintro ⟨s,t⟩ ⟨⟨u,v⟩,⟨b,c⟩,e,ne⟩
  refine ⟨⟨u,v.le⟩,⟨b,c.le⟩,e,fun g => ?_⟩
  change Function.Periodic z (s-t) at g
  change s≠t at ne
  change 0≤s at u
  change s<L at v
  change 0≤t at b
  change t<L at c
  rcases lt_or_gt_of_ne ne with k|k
  · linarith only [u,c,h _ (by linarith : 0< -(s-t)) g.neg]
  · linarith only [v,b,h _ (sub_pos.mpr k) g]

end ClosedSimilarity.ShapeMoments.Shooting
#print axioms ClosedSimilarity.ShapeMoments.Shooting.finite_crossings
#print axioms ClosedSimilarity.ShapeMoments.Shooting.finite_pairs
