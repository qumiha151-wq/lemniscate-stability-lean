import SolitonClassification.MeanCurvatureBarrier

noncomputable section
open Set Filter Metric MeasureTheory
namespace ClosedSimilarity.MeanCurvatureBarrier

private lemma stress_continuous (b c : ℝ) : Continuous (stress b c) := by
  unfold stress
  fun_prop

/-- One constant controls all time intervals of this bounded physical orbit. -/
theorem uniform_drift {b c M R : ℝ} {f : ℝ→ThreeQuarter.State} (hc : c^4=2)
    (df : ∀s,HasDerivAt f (ThreeQuarter.field b (f s)) s)
    (bounds : ∀s,|f s 0|≤M ∧ |f s 2|≤R ∧ |f s 3|≤R) :
    ∃D≥0,∀s t,s≤t → (∀r∈Icc s t,-threshold≤f r 0/c) →
      gain*(t-s) ≤ D + weight*(∫r in s..t,f r 0/c) := by
  obtain ⟨B,cap⟩:=ThreeQuarter.state_bound_from_geometry df bounds
  obtain ⟨U,hu⟩:=(isCompact_closedBall (0:ThreeQuarter.State) B).exists_bound_of_continuousOn
    (stress_continuous b c).continuousOn
  have hb (s : ℝ) : |stress b c (f s)| ≤ U := by
    apply hu
    simpa only [mem_closedBall,dist_zero_right] using cap s
  refine ⟨2*max U 0,by positivity,?_⟩
  intro s t hst side
  have h:=segment (ThreeQuarter.fromPhysical f df) hc hst side
  simp only [ThreeQuarter.point_fromPhysical] at h
  change gain*(t-s) ≤ stress b c (f t)-stress b c (f s)+weight*(∫r in s..t,f r 0/c) at h
  linarith [(abs_le.mp (hb t)).2,(abs_le.mp (hb s)).1,le_max_left U 0]

theorem long_nonpositive_turn_window {b c M R : ℝ} {f : ℝ→ThreeQuarter.State} (hc : c^4=2)
    (df : ∀s,HasDerivAt f (ThreeQuarter.field b (f s)) s)
    (bounds : ∀s,|f s 0|≤M ∧ |f s 2|≤R ∧ |f s 3|≤R) :
    ∃T≥0,∀s t,T<t-s → (∫r in s..t,f r 0/c) ≤ 0 →
      ∃r∈Icc s t,f r 0/c < -threshold := by
  obtain ⟨D,non,drift⟩:=uniform_drift hc df bounds
  have pos : 0<gain := by norm_num [gain]
  refine ⟨D/gain,div_nonneg non pos.le,?_⟩
  intro s t long mean
  by_contra! side
  have le : s≤t := by linarith [div_nonneg non pos.le]
  have h:=drift s t le side
  have q:=(div_lt_iff₀ pos).mp long
  rw [mul_comm (t-s)] at q
  linarith [mul_nonpos_of_nonneg_of_nonpos (by norm_num [weight] : 0≤weight) mean]

/-- Physical whole-line trajectories with bounded position and curvature have
both excursions on every sufficiently long segment of zero signed turning. -/
theorem long_zero_turn_windows {b c M R : ℝ} {f : ℝ→ThreeQuarter.State} (hc : c^4=2)
    (pc : 0<c) (df : ∀s,HasDerivAt f (ThreeQuarter.field b (f s)) s)
    (bounds : ∀s,|f s 0|≤M ∧ |f s 2|≤R ∧ |f s 3|≤R) :
    ∃T≥0,∀s t,T<t-s → (∫r in s..t,f r 0)=0 →
      (∃r∈Icc s t,f r 0 < -(693/800)*c) ∧ (∃r∈Icc s t,(693/800)*c < f r 0) := by
  obtain ⟨T,non,low⟩:=long_nonpositive_turn_window hc df bounds
  have neg : (-c)^4=2 := by rw [show (-c)^4=c^4 by ring,hc]
  obtain ⟨U,_,high⟩:=long_nonpositive_turn_window neg df bounds
  refine ⟨max T U,non.trans (le_max_left _ _),?_⟩
  intro s t long turn
  have mean (d : ℝ) : (∫r in s..t,f r 0/d)≤0 := by rw [intervalIntegral.integral_div,turn,zero_div]
  obtain ⟨r,hr,lo⟩:=low s t ((le_max_left _ _).trans_lt long) (mean c)
  obtain ⟨q,hq,hi⟩:=high s t ((le_max_right _ _).trans_lt long) (mean (-c))
  refine ⟨⟨r,hr,(div_lt_iff₀ pc).mp lo⟩,q,hq,?_⟩
  have h : -threshold*(-c)<f q 0 := (div_lt_iff_of_neg (neg_lt_zero.mpr pc)).mp hi
  simpa [threshold] using h

#print axioms long_zero_turn_windows
end ClosedSimilarity.MeanCurvatureBarrier
