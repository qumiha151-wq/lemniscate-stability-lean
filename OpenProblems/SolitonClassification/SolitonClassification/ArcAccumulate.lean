import SolitonClassification.ArcArcs

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments.Shooting
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

open Images

variable {z w : ℝ → ℂ} {L M s t : ℝ}

theorem punctured {u : ℕ → ℝ} (h : Tendsto u atTop (𝓝 t)) (i : Function.Injective u) :
    Tendsto u atTop (𝓝[≠] t) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨h,?_⟩
  by_cases a : ∃ n, u n=t
  · obtain ⟨n,rfl⟩ := a
    filter_upwards [eventually_gt_atTop n] with r hr
    exact fun e => hr.ne' (i e)
  · exact Eventually.of_forall fun n e => a ⟨n,e⟩

theorem accumulate (d : Function.Periodic z L) (e : Function.Periodic w M)
    (a : 0<L) (b : 0<M) (k : (Set.range z ∩ Set.range w).Infinite) :
    ∃ (u v : ℕ → ℝ) (s t : ℝ), Tendsto u atTop (𝓝 s) ∧ Tendsto v atTop (𝓝[≠] t) ∧
      ∀ n, z (u n)=w (v n) := by
  let p := k.natEmbedding _
  choose x r h using fun n => compact_parameters d a (p n).property.1
  choose y l f using fun n => compact_parameters e b (p n).property.2
  have i : Function.Injective y := by
    intro n m ne
    apply p.injective
    apply Subtype.ext
    exact (f n).symm.trans ((congrArg w ne).trans (f m))
  obtain ⟨q,_,φ,g,u⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq
    (x:=fun n => (x n,y n)) (fun n => ⟨r n,l n⟩)
  exact ⟨x ∘ φ,y ∘ φ,q.1,q.2,continuous_fst.continuousAt.tendsto.comp u,
    punctured (continuous_snd.continuousAt.tendsto.comp u) (i.comp g.injective),
    fun n => (h _).trans (f _).symm⟩

end ClosedSimilarity.ShapeMoments.Shooting
#print axioms ClosedSimilarity.ShapeMoments.Shooting.punctured
#print axioms ClosedSimilarity.ShapeMoments.Shooting.accumulate
