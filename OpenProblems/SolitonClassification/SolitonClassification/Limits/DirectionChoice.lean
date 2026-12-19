import SolitonClassification.Limits.RadialLine

/-! # Continuity selects one of the two unit square roots -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem choose_direction {v : ℂ} {δ : ℝ} {S : Set ℝ} {x : ℝ} {f : ℝ → ℂ}
    (hv : ‖v‖=1) (p : 0<δ) (e : δ≤1) (s : IsPreconnected S) (c : Continuous f)
    (h : ∀ y∈S, dist (f y^2) (v^2)<δ^2) (m : x∈S) (i : dist (f x) v<δ) :
    ∀ y∈S, dist (f y) v<δ := by
  have d : Disjoint (f ⁻¹' Metric.ball v δ) (f ⁻¹' Metric.ball (-v) δ) := by
    rw [Set.disjoint_left]
    intro y u w
    have j := dist_triangle_left v (-v) (f y)
    rw [opposite_dist,hv] at j
    linarith [Metric.mem_ball.mp u,Metric.mem_ball.mp w]
  have b : S ⊆ (f ⁻¹' Metric.ball v δ) ∪ (f ⁻¹' Metric.ball (-v) δ) := by
    intro y hy
    change dist (f y) v<δ ∨ dist (f y) (-v)<δ
    by_contra! g
    have r := h y hy
    rw [dist_eq_norm_sub,sq_sub_sq,norm_mul] at r
    have a := mul_le_mul g.1 g.2 p.le dist_nonneg
    rw [←sq,dist_eq_norm_sub,dist_eq_norm_sub,sub_neg_eq_add] at a
    rw [mul_comm] at r
    exact r.not_ge a
  exact fun _ hy => s.subset_left_of_subset_union (Metric.isOpen_ball.preimage c)
    (Metric.isOpen_ball.preimage c) d b ⟨x,m,i⟩ hy

theorem lift_direction {f : ℕ → ℝ → ℂ} {x : ℝ} {v : ℂ}
    (c : ∀ n, Continuous (f n)) (h : ‖v‖=1)
    (i : Tendsto (fun n => f n x) atTop (𝓝 v))
    (e : Tendsto (fun p => f p.1 p.2 ^ 2) (focus x) (𝓝 (v^2))) :
    Tendsto (fun p => f p.1 p.2) (focus x) (𝓝 v) := by
  rw [Metric.tendsto_nhds]
  intro ε r
  let δ := min ε 1
  have l : 0<δ := by unfold δ;positivity
  obtain ⟨P,hP,Q,hQ,b⟩ := eventually_prod_iff.mp
    (Metric.tendsto_nhds.mp e (δ^2) (sq_pos_of_pos l))
  obtain ⟨a,t,y⟩ := Metric.eventually_nhds_iff_ball.mp hQ
  refine eventually_prod_iff.mpr ⟨_,hP.and (Metric.tendsto_nhds.mp i δ l),
    _,Metric.ball_mem_nhds x t,?_⟩
  intro n hn z hz
  exact (choose_direction h l (min_le_right _ _) (convex_ball x a).isPreconnected (c n)
    (fun u hu => b hn.1 (y u hu)) (Metric.mem_ball_self t) hn.2 z hz).trans_le
    (min_le_left _ _)

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.choose_direction
#print axioms ClosedSimilarity.Limits.lift_direction
