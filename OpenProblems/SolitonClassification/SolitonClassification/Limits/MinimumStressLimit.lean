import SolitonClassification.Limits.PrescribedTurn

/-! # The minimum stress measures the square of the limiting axis ratio -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem Ellipse.lower_weight {Y W : ℝ → ℂ} (e : Ellipse Y W) (t : ℝ) :
    ratio Y^2≤‖W t‖ := by
  obtain ⟨i,j⟩ := e.ratio_bounds
  rw [←radius_sq,e.weight,weight_sq]
  let θ := angleFrom W 0 t
  have a : ratio Y^2≤1 := by nlinarith
  have r := mul_le_of_le_one_left (sq_nonneg (cos θ)) a
  change _≤cos θ^2+ratio Y^2*sin θ^2
  linarith [congrArg (fun x => ratio Y^2*x) (sin_sq_add_cos_sq θ)]

theorem Convergence.minimum_limit {p : ℕ → Profile} {Y W : ℝ → ℂ}
    (a : Convergence (fun n => (p n).slow) Y W) (e : Ellipse Y W) {L : ℝ}
    (l : Tendsto (fun n => (p n).length) atTop (𝓝 L)) :
    Tendsto (fun n => (p n).minimumStress) atTop (𝓝 (ratio Y^2)) := by
  choose x i j k using fun n => (p n).least_stress
  apply tendsto_order.mpr
  constructor
  · intro b u
    by_contra m
    obtain ⟨φ,h,v⟩ := extraction_of_frequently_atTop
      ((not_eventually.mp m).and_eventually
        (l.eventually_lt_const (by linarith : L<L+1)))
    have g (n : ℕ) : x (φ n)∈Icc 0 (L+1) := ⟨(i _).1,((i _).2.trans (v n).2).le⟩
    obtain ⟨t,_,ψ,r,y⟩ := isCompact_Icc.tendsto_subseq g
    have q := (a.norm t).comp ((h.tendsto_atTop.comp r.tendsto_atTop).prodMk y)
    have f : ‖W t‖≤b := le_of_tendsto q (Eventually.of_forall fun n =>
      (j _).trans_le (le_of_not_gt (v (ψ n)).1))
    exact u.not_ge ((e.lower_weight t).trans f)
  intro b u
  obtain ⟨t,v⟩ := e.min_weight
  have f := (a.value t).norm.eventually_lt_const (v.trans_lt u)
  exact f.mono fun n m => (k n _).trans_lt m

theorem zero_turn_vanishes {p : ℕ → Profile}
    (h : Tendsto (fun n => (p n).H) atTop atTop) (v : ∀ n, (p n).rotation=0) :
    Tendsto (fun n => (p n).minimumStress) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro b i
    refine Eventually.of_forall fun n => ?_
    obtain ⟨t,_,k,_⟩ := (p n).least_stress
    exact i.trans_le (((p n).slow.w_nn _).trans_eq k)
  intro b i
  obtain ⟨R,r⟩ := zero_turn_low i
  filter_upwards [h.eventually (eventually_ge_atTop R)] with n m
  obtain ⟨t,k⟩ := r _ m (v n)
  obtain ⟨_,_,_,j⟩ := (p n).least_stress
  exact (j t).trans_lt k

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Convergence.minimum_limit
#print axioms ClosedSimilarity.Limits.zero_turn_vanishes
