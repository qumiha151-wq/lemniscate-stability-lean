import SolitonClassification.Limits.SuccessorGap

/-! # A sequence of nonconstant normalized differences cannot collapse -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Phased

theorem separation_limit {D : ℝ → State} {d : ℕ → ℝ → State}
    {u : ℕ → ℝ} {L : ℝ} (l : Tendsto u atTop (𝓝 L))
    (t : ∀ x, Tendsto (fun j => d j.1 j.2) (focus x) (𝓝 (D x)))
    (b : ∀ n, ∃ x∈Icc 0 (u n), ∃ y∈Icc 0 (u n), 1≤‖d n x-d n y‖) :
    0<L ∧ ∃ x∈Icc 0 L, ∃ y∈Icc 0 L, 1≤‖D x-D y‖ := by
  choose x i y j a using b
  let K := Icc 0 (L+1)
  have f : ∀ᶠ n in atTop, (x n,y n)∈K ×ˢ K := by
    filter_upwards [l.eventually_lt_const (lt_add_one _)] with n z
    exact ⟨⟨(i n).1,(i n).2.trans z.le⟩,⟨(j n).1,(j n).2.trans z.le⟩⟩
  obtain ⟨⟨s,v⟩,_,φ,p,q⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq' (x:=fun n => (x n,y n)) f.frequently
  have hx : Tendsto (x ∘ φ) atTop (𝓝 s) := (continuous_fst.tendsto _).comp q
  have hy : Tendsto (y ∘ φ) atTop (𝓝 v) := (continuous_snd.tendsto _).comp q
  have u := p.tendsto_atTop
  have g := le_of_tendsto_of_tendsto hx (l.comp u) (Eventually.of_forall fun n => (i (φ n)).2)
  have h := le_of_tendsto_of_tendsto hy (l.comp u) (Eventually.of_forall fun n => (j (φ n)).2)
  have C : s∈Icc 0 L := ⟨ge_of_tendsto hx (Eventually.of_forall fun n => (i (φ n)).1),g⟩
  have E : v∈Icc 0 L := ⟨ge_of_tendsto hy (Eventually.of_forall fun n => (j (φ n)).1),h⟩
  have m : 1≤‖D s-D v‖ := ge_of_tendsto
    ((((t s).comp (u.prodMk hx)).sub ((t v).comp (u.prodMk hy))).norm)
    (Eventually.of_forall fun n => a (φ n))
  refine ⟨(C.1.trans C.2).lt_of_ne ?_,s,C,v,E,m⟩
  intro w
  have e : s=v := by linarith [C.1,C.2,E.1,E.2]
  rw [e,sub_self,norm_zero] at m
  exact one_pos.not_ge m

end Phased

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Phased.separation_limit
