import LengthGrowth.ActualFlow.LoopCell

/-! A reflected field inherits the uniform time modulus of its unit
cell. Combining this with continuity along each spatial slice gives
joint continuity, including at the reflection points. -/

noncomputable section
open Set
namespace LengthGrowth.RotatingFront.Rows.Join

def LoopLocal (f : ℝ → ℝ → ℝ) :=
  ∀ ⦃a T : ℝ⦄, 0 < a → a ≤ T →
    ContinuousOn (Function.uncurry f) (Icc a T ×ˢ (univ : Set ℝ))

variable {f F : ℝ → ℝ → ℝ}

private theorem loop_joint (hf : ArcLocal f)
    (hc : ∀ t, 0 < t → Continuous (F t))
    (he : ∀ z, ∃ x ∈ Icc (0:ℝ) 1, ∀ r t, dist (F r z) (F t z) = dist (f r x) (f t x)) :
    LoopLocal F := by
  intro a T ha hT p hp
  have hu := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous (hf ha hT)
  have hs : ContinuousAt (F p.1) p.2 := (hc p.1 (ha.trans_le hp.1.1)).continuousAt
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,h₁⟩ := Metric.uniformContinuousOn_iff.mp hu (ε/2) (by positivity)
  obtain ⟨η,hη,h₂⟩ := Metric.continuousAt_iff.mp hs (ε/2) (by positivity)
  refine ⟨min δ η,lt_min hδ hη,?_⟩
  intro q hq hd
  rw [Prod.dist_eq,max_lt_iff] at hd
  obtain ⟨x,hx,h⟩ := he q.2
  have hr : dist (q.1,x) (p.1,x) < δ := by
    rw [dist_prod_same_right]
    exact hd.1.trans_le (min_le_left _ _)
  have hm : dist (F q.1 q.2) (F p.1 q.2) < ε/2 := by
    rw [h]
    exact h₁ (q.1,x) ⟨hq.1,hx⟩ (p.1,x) ⟨hp.1,hx⟩ hr
  have hn := h₂ (hd.2.trans_le (min_le_right _ _))
  exact (dist_triangle (F q.1 q.2) (F p.1 q.2) (F p.1 p.2)).trans_lt
    ((add_lt_add hm hn).trans_eq (add_halves ε))

private theorem sign_abs {s : ℝ} (h : s = 1 ∨ s = -1) : |s| = 1 := by
  rcases h with rfl|rfl <;> simp

theorem ArcLocal.mirror_cont (hf : ArcLocal f) {n : ℕ}
    (hc : ∀ t, 0 < t → Continuous (arcMirror n (f t))) :
    LoopLocal (fun t => arcMirror n (f t)) := by
  refine loop_joint hf hc ?_
  intro z
  obtain ⟨x,s,d,h⟩ := loop_cell z
  refine ⟨x,h.mem,?_⟩
  intro r t
  rw [h.mirror,h.mirror,Real.dist_eq,Real.dist_eq,← mul_sub,← mul_sub,abs_mul,abs_mul,
    abs_pow,sign_abs h.sign,sign_abs h.direction,one_pow,one_mul,one_mul]

theorem ArcLocal.fold_cont (hf : ArcLocal f) {n : ℕ}
    (hc : ∀ t, 0 < t → Continuous (arcFold n (f t))) :
    LoopLocal (fun t => arcFold n (f t)) := by
  refine loop_joint hf hc ?_
  intro z
  obtain ⟨x,s,d,h⟩ := loop_cell z
  refine ⟨x,h.mem,?_⟩
  intro r t
  rw [h.fold,h.fold,Real.dist_eq,Real.dist_eq,← mul_sub,abs_mul,abs_pow,
    sign_abs h.direction,one_pow,one_mul]

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.ArcLocal.mirror_cont
#print axioms LengthGrowth.RotatingFront.Rows.Join.ArcLocal.fold_cont
