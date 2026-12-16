import SolitonClassification.MomentTest

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

/-- On a compact period, an implication at a zero set admits
polynomial inequalities with arbitrarily small uniform slack. -/
theorem order_test {f g : ℝ → ℝ} {L : ℝ} (hl : 0<L)
    (cf : Continuous f) (cg : Continuous g)
    (pf : Function.Periodic f L) (pg : Function.Periodic g L)
    (hf : ∀ s, 0≤f s) :
    (∀ t, f t=0 → 0≤g t) ↔
    ∀ n : ℕ, ∃ j : ℕ, ∀ t, 0≤(j:ℝ)*f t+g t+1/((n:ℝ)+1) := by
  constructor
  · intro h n
    let e := 1/((n:ℝ)+1)
    have he : 0<e := by unfold e; positivity
    let A := Icc 0 L
    let B := A ∩ {x | g x ≤ -e}
    have a : IsCompact A := isCompact_Icc
    have b : IsCompact B := a.inter_right (isClosed_le cg continuous_const)
    have bound : ∃ j : ℕ, ∀ t∈A, 0≤(j:ℝ)*f t+g t+e := by
      by_cases d : B.Nonempty
      · obtain ⟨p,hp,v⟩ := b.exists_isMinOn d cf.continuousOn
        obtain ⟨q,_,w⟩ := b.exists_isMinOn d cg.continuousOn
        have r : 0<f p := (hf p).lt_of_ne (by
          intro h0
          have t : g p ≤ -e := hp.2
          linarith [h p h0.symm])
        obtain ⟨j,hj⟩ := exists_nat_gt (-g q/f p)
        rw [div_lt_iff₀ r] at hj
        refine ⟨j,fun t ht => ?_⟩
        by_cases k : g t≤ -e
        · have y : t∈B := ⟨ht,k⟩
          have m := mul_le_mul_of_nonneg_left (v y) (Nat.cast_nonneg (α:=ℝ) j)
          have hgt : g q ≤ g t := w y
          linarith only [he,m,hj,hgt]
        · linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (hf t)]
      · refine ⟨0,fun t ht => ?_⟩
        have k : ¬ g t≤ -e := fun v => d ⟨t,ht,v⟩
        rw [Nat.cast_zero,zero_mul]
        linarith
    obtain ⟨j,hj⟩ := bound
    refine ⟨j,fun t => ?_⟩
    have pp : Function.Periodic (fun t => (j:ℝ)*f t+g t+e) L := by
      intro t
      simp only [pf t,pg t]
    obtain ⟨u,hu,d⟩ := pp.exists_mem_Ico₀ hl t
    exact d.symm ▸ hj u ⟨hu.1,hu.2.le⟩
  · intro h t r
    by_contra! a
    obtain ⟨n,v⟩ := exists_nat_one_div_lt (neg_pos.mpr a)
    obtain ⟨j,k⟩ := h n
    specialize k t
    rw [r,mul_zero] at k
    linarith

theorem sample_test {f : ℝ → ℝ} {L : ℝ} (hl : 0<L) (cf : Continuous f) :
    (∀ q : ℚ, 0≤f (q*L)) ↔ ∀ t, 0≤f t := by
  refine ⟨fun h t => ?_,fun h q => h _⟩
  have a := Rat.denseRange_cast.induction_on (p:=fun x : ℝ => 0≤f (x*L)) (t/L)
    (isClosed_le continuous_const (by fun_prop)) h
  rwa [div_mul_cancel₀ _ hl.ne'] at a

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.order_test
#print axioms ClosedSimilarity.ShapeMoments.sample_test
