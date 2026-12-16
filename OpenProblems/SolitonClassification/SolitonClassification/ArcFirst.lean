import SolitonClassification.ArcRepeat

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments.Shooting
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable {p : Signature}

theorem hit (p : Signature) (s : ℝ) :
    Function.Periodic (route p) s ↔ route p s=initial p := by
  constructor
  · intro h
    simpa only [zero_add,route_zero] using h 0
  · intro d t
    rw [add_comm]
    unfold route at d ⊢
    rw [advance,d]

def durations (p : Signature) := {t | 0<t ∧ Function.Periodic (route p) t}

theorem positive_gap (p : Signature) :
    ∃ r : ℝ, 0<r ∧ ∀ t∈durations p, r≤t := by
  have h := hasDerivAt_pi.mp (route_rate p 0) .x
  rw [route_zero] at h
  have a : ∀ᶠ s in 𝓝[≠] (0:ℝ), route p s .x ≠ initial p .x :=
    h.eventually_ne (show (1:ℝ) ≠ 0 from one_ne_zero)
  obtain ⟨r,hr,v⟩ := Metric.mem_nhdsWithin_iff.mp a
  refine ⟨r,hr,fun t d => ?_⟩
  by_contra! n
  have j : t∈ball (0:ℝ) r := by rwa [mem_ball,Real.dist_eq,sub_zero,abs_of_pos d.1]
  exact v ⟨j,d.1.ne'⟩ (congrFun ((hit p t).mp d.2) .x)

theorem least (h : Canonical p) : ∃ r, IsLeast (durations p) r := by
  obtain ⟨a,d,u⟩ := positive_gap p
  have f : Continuous (route p) :=
    continuous_iff_continuousAt.mpr fun s => (route_rate p s).continuousAt
  let D := Icc a (p 0) ∩ {t | route p t=initial p}
  have e : p 0 ∈ durations p := ⟨h.1,(periodic_iff p).mp h.2.1⟩
  have k : IsCompact D := isCompact_Icc.inter_right (isClosed_eq f continuous_const)
  have j : p 0 ∈ D := ⟨⟨u _ e,le_rfl⟩,(hit _ _).mp e.2⟩
  obtain ⟨r,v,q⟩ := k.exists_isMinOn ⟨_,j⟩ continuousOn_id
  refine ⟨r,⟨d.trans_le v.1.1,(hit p r).mpr v.2⟩,fun t w => ?_⟩
  rcases le_total t (p 0) with l|l
  · exact q (show t∈D from ⟨⟨u _ w,l⟩,(hit _ _).mp w.2⟩)
  · exact v.1.2.trans l

theorem multiples {r : ℝ} (h : IsLeast (durations p) r) (t : ℝ) :
    t∈durations p ↔ ∃ n : ℕ, 0<n ∧ t=n*r := by
  have a := h.1.1
  have d := h.1.2
  constructor
  · rintro ⟨g,k⟩
    let n := ⌊t/r⌋₊
    have j : n*r ≤ t := (le_div_iff₀ a).mp (Nat.floor_le (div_pos g a).le)
    have w : t < ((n:ℝ)+1)*r := (div_lt_iff₀ a).mp (Nat.lt_floor_add_one _)
    have e : t=n*r := by
      by_contra z
      have v : t-n*r∈durations p :=
        ⟨sub_pos.mpr (lt_of_le_of_ne j (Ne.symm z)),k.sub_period (d.nat_mul n)⟩
      linarith [h.2 v]
    refine ⟨n,?_,e⟩
    by_contra! l
    rw [Nat.eq_zero_of_le_zero l,Nat.cast_zero,zero_mul] at e
    exact g.ne' e
  · rintro ⟨n,w,rfl⟩
    exact ⟨by positivity,d.nat_mul n⟩

end ClosedSimilarity.ShapeMoments.Shooting
#print axioms ClosedSimilarity.ShapeMoments.Shooting.hit
#print axioms ClosedSimilarity.ShapeMoments.Shooting.positive_gap
#print axioms ClosedSimilarity.ShapeMoments.Shooting.least
#print axioms ClosedSimilarity.ShapeMoments.Shooting.multiples
