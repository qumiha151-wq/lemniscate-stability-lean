import SolitonClassification.Limits.DerivativeLimit

/-! # Compactness on the entire line for uniformly bounded Lipschitz families -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

variable {E : Type} [NormedAddCommGroup E] [ProperSpace E]
  {f : ℕ → ℝ → E} {C : ℝ}

theorem compact_dense (bd : ∀ n t, ‖f n t‖≤C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ t : ℚ, CauchySeq (fun n => f (φ n) t) := by
  let g := fun (n : ℕ) (t : ℚ) => f n t
  have h := isCompact_pi_infinite (fun _ : ℚ => isCompact_closedBall (0:E) C)
  obtain ⟨a,_,φ,k,m⟩ := h.tendsto_subseq (x:=g)
    (fun n t => mem_closedBall_zero_iff.mpr (bd n t))
  exact ⟨φ,k,fun t => (tendsto_pi_nhds.mp m t).cauchySeq⟩

omit [ProperSpace E] in
theorem dense_to_real (hc : 0<C)
    (lip : ∀ n s t, dist (f n s) (f n t) ≤ C*dist s t)
    (q : ∀ t : ℚ, CauchySeq (fun n => f n t)) (s : ℝ) :
    CauchySeq (fun n => f n s) := by
  rw [Metric.cauchySeq_iff]
  intro ε p
  obtain ⟨t,h⟩ := Rat.denseRange_cast.exists_dist_lt s
    (show 0<ε/3/C by positivity)
  have i := (lt_div_iff₀ hc).mp h
  obtain ⟨N,j⟩ := Metric.cauchySeq_iff.mp (q t) (ε/3) (by positivity)
  refine ⟨N,fun m hm n hn => ?_⟩
  have b := lip n t s
  rw [dist_comm (t:ℝ) s] at b
  exact lt_of_le_of_lt (dist_triangle4 _ (f m t) (f n t) _)
    (by linarith [lip m s t,j m hm n hn])

theorem compact_family (hc : 0<C)
    (bd : ∀ n t, ‖f n t‖≤C) (lip : ∀ n s t, dist (f n s) (f n t) ≤ C*dist s t) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ F : ℝ → E,
      ∀ t, Tendsto (fun p => f (φ p.1) p.2) (focus t) (𝓝 (F t)) := by
  obtain ⟨φ,hφ,J⟩ := compact_dense bd
  have a t := cauchySeq_tendsto_of_complete (dense_to_real
    (f:=fun n => f (φ n)) hc (fun n => lip (φ n)) J t)
  choose F hF using a
  refine ⟨φ,hφ,F,fun t => Metric.tendsto_nhds.mpr ?_⟩
  intro ε p
  have i := Metric.tendsto_nhds.mp (hF t) (ε/2) (by positivity)
  refine eventually_prod_iff.mpr ⟨_,i,fun s => s∈Metric.ball t (ε/2/C),
    Metric.ball_mem_nhds t (by positivity),?_⟩
  intro n hn s hs
  have g := (lt_div_iff₀ hc).mp (Metric.mem_ball.mp hs)
  exact lt_of_le_of_lt (dist_triangle _ (f (φ n) t) _) (by linarith [lip (φ n) s t])

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.compact_family
