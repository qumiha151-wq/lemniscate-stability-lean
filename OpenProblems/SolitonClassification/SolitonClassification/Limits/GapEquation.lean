import SolitonClassification.Limits.CorrectedGap

/-! # The limit of normalized displacements satisfies the averaged variational equation -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Phased

namespace Pair
variable {r c : ℕ → ℝ} {f g : ℕ → ℝ → State} {z : State}
    (a : Pair r c f g z)
include a

theorem linearize {D : ℝ → State}
    (d : ∀ t, Tendsto (fun p => gap c f g p.1 p.2) (focus t) (𝓝 (D t))) (t : ℝ) :
    HasDerivAt D (fderiv ℝ mean z (D t)) t := by
  apply vector_limit (f:=dGap r c f g) (u:=fun p => velocity r c f g p.1 p.2) _
    (Eventually.of_forall fun p => a.difference_d p.1 p.2)
  · have i : Tendsto Prod.fst (focus t) atTop := tendsto_fst
    have m := scaled_mean (l:=focus t) (u:=fun p => f p.1 p.2) (v:=fun p => g p.1 p.2)
      (c:=fun p => c p.1) a.pos (a.left.sample i Prod.snd) (a.right.sample i Prod.snd)
      (d t) (fun p => a.bound p.1 p.2)
    have j := a.vanish (L:=error) (fun s =>
      error_smooth (q:=(data 0 s,z)) a.pos (speed_live a.pos s)) i Prod.snd
      ((eps_limit a.limit).comp i)
    simpa only [add_zero,velocity,Function.comp_def] using m.add j
  intro x
  have m := (d x).comp (tendsto_id.prodMk tendsto_const_nhds)
  have j := a.vanish (L:=primitive) (fun s =>
    (primitive_smooth (q:=(data 0 s,z)) a.pos).of_le (by norm_num)) tendsto_id
    (fun _ => x) (show Tendsto (fun n => 2*eps (r n)) atTop (𝓝 0) by
      simpa only [mul_zero] using (eps_limit a.limit).const_mul 2)
  simpa only [dGap,Function.comp_def,id_eq,sub_zero] using m.sub j

theorem limit_equation :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ D : ℝ → State,
      (∀ t, Tendsto (fun p => gap c f g (φ p.1) p.2) (focus t) (𝓝 (D t))) ∧
      ∀ t, HasDerivAt D (fderiv ℝ mean z (D t)) t := by
  obtain ⟨φ,i,D,m⟩ := a.compact
  exact ⟨φ,i,D,m,(a.subsequence i).linearize m⟩

end Pair

end Phased

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Phased.Pair.limit_equation
