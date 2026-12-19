import SolitonClassification.Limits.LoopScale

/-! # Self-intersections stay separated wherever the initial stress is positive -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

/-- A lower stress bound at the first point suffices. No phase cases,
turning bound or global lower stress hypothesis is necessary. -/
theorem no_short_return {δ : ℝ} (d : 0<δ) :
    ∃ η : ℝ, 0<η ∧ ∃ R : ℝ, ∀ p : Profile, R≤p.H → ∀ s t : ℝ,
      s<t → t-s≤η → δ≤p.slow.w s → p.slow.Y t≠p.slow.Y s := by
  obtain ⟨B,b,e⟩ := periodic_scalar
    (continuous_iff_continuousAt.mpr fun x => (excess_d x).continuousAt) excess_p
  let C := Profile.universal
  let M := 8*C*B
  let k := γ*(δ/2)/4
  let r := k/M
  have c : 0<C := zero_lt_one.trans_le Profile.universal_large
  have m : 0<M := by have := zero_lt_one.trans_le b;unfold M;positivity
  have g : 0<k := by have := γ_pos;unfold k;positivity
  have i : 0<r := div_pos g m
  have v : Tendsto mesh atTop (𝓝 0) := by
    unfold mesh
    simpa only [neg_div] using tendsto_rpow_neg_atTop (show 0<(1:ℝ)/3 by norm_num)
  have w := (v.pow 2).const_mul M
  rw [zero_pow (by decide : (2:ℕ)≠0),mul_zero] at w
  obtain ⟨R,h⟩ := eventually_atTop.mp (w.eventually_lt_const g)
  refine ⟨min (δ/2) (min k (r^2/2))/C,by positivity,max R 1,?_⟩
  intro p hp s t l j y z
  have a := p.windowData ((le_max_right _ _).trans hp)
  rw [le_div_iff₀ c,mul_comm] at j
  obtain ⟨j₁,j₂,j₃⟩ := (show C*(t-s)≤δ/2 ∧ C*(t-s)≤k ∧ C*(t-s)≤r^2/2 by
    simpa only [le_min_iff] using j)
  have f (x : ℝ) (q : x∈Icc s t) : δ/2≤p.slow.w x := by
    have u := a.lip x s
    rw [abs_of_nonneg (sub_nonneg.mpr q.1)] at u
    have u' := (abs_le.mp u).1
    change -(C*(x-s)) ≤ _ at u'
    linarith [mul_le_mul_of_nonneg_left (sub_le_sub_right q.2 s) c.le]
  have n : M*r<γ*(δ/2)/2 := by
    rw [show M*r=k from mul_div_cancel₀ _ m.ne']
    unfold k at *;linarith
  exact forbid_loop (by have := γ_pos;positivity) p.slow.hp (sub_pos.mpr l) i n j₃
    (p.slow.return_bending p.sized a.large l z r)
    (a.loop_bound p.sized b e l z f (h _ ((le_max_left _ _).trans hp)).le j₂)

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.no_short_return
