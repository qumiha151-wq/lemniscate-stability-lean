import SolitonClassification.Limits.QuietLine

/-! # One common line for every connected component away from simultaneous zeros -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Chain
variable {Y W : ℝ → ℂ} {s t c d : ℝ} (a : Chain Y W)
include a

theorem bearing_near (h : 0<reach Y W s) :
    ∀ᶠ t in 𝓝 s, bearing Y W s=bearing Y W t := by
  by_cases k : W s=0
  · rw [reach_zero k,norm_pos_iff] at h
    obtain ⟨r,i,m⟩ := Metric.eventually_nhds_iff_ball.mp (a.yc.continuousAt.eventually_ne h)
    have f := (convex_ball s r).ordConnected
    filter_upwards [Metric.ball_mem_nhds s i] with y hy
    rcases le_total s y with e|e
    · exact a.interval_line e (.inl k) (fun x hx => m x (f.out (Metric.mem_ball_self i) hy hx))
    exact (a.interval_line e (.inr k) (fun x hx => m x (f.out hy (Metric.mem_ball_self i) hx))).symm
  obtain ⟨c,u,m⟩ := a.contains (norm_pos_iff.mpr k)
  filter_upwards [(a.span_open c).eventually_mem m] with y hy
  rw [(a.passage u).1] at m hy
  rw [a.passage_line u (Ioo_subset_Icc_self m),a.passage_line u (Ioo_subset_Icc_self hy)]

theorem bearing_eq {S : Set ℝ} (j : IsPreconnected S)
    (h : ∀ x∈S, 0<reach Y W x) (i : s∈S) (k : t∈S) :
    bearing Y W s=bearing Y W t :=
  j.induction₂ (fun x y => bearing Y W x=bearing Y W y)
    (fun x u => (a.bearing_near (h x u)).filter_mono nhdsWithin_le_nhds)
    (fun _ _ _ _ _ _ v w => v.trans w) (fun _ _ _ _ v => v.symm) i k

theorem common_line {S : Set ℝ} (j : IsPreconnected S)
    (h : ∀ x∈S, 0<reach Y W x) (i : s∈S) :
    ∃ v : ℂ, v≠0 ∧ ∀ x∈S, ∃ r q : ℝ, Y x=(r:ℂ)*v ∧ W x=(q:ℂ)*v := by
  have u : ∃ v : ℂ, v≠0 ∧ bearing Y W s=line v := by
    unfold bearing
    split_ifs with p
    · exact ⟨Y s,norm_pos_iff.mp ((reach_zero p) ▸ h s i),rfl⟩
    exact ⟨W s,p,rfl⟩
  obtain ⟨v,m,b⟩ := u
  refine ⟨v,m,fun x hx => ?_⟩
  have g (z : ℂ) (e : z=bearing Y W x*conj z) : ∃ r : ℝ, z=(r:ℂ)*v := by
    rw [←a.bearing_eq j h i hx,b,line,div_mul_eq_mul_div,eq_div_iff
      (by simpa using m : conj v≠0)] at e
    exact collinear (sub_eq_zero.mpr e) m
  obtain ⟨r,hr⟩ := g _ (a.aligned x).1
  obtain ⟨q,hq⟩ := g _ (a.aligned x).2
  exact ⟨r,q,hr,hq⟩

end Chain

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Chain.bearing_near
#print axioms ClosedSimilarity.Limits.Chain.bearing_eq
#print axioms ClosedSimilarity.Limits.Chain.common_line
