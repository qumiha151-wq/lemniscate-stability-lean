import BernoulliFlow.ReferenceLaw

/-! # Moment control and the physical fourth-root growth question -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
open LengthGrowth LengthGrowth.ActualFlow
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace BernoulliFlow


open OneTurnFlow

theorem upper (p : ClosedFrenetCurve) :
    4*π^2*entropy p ≤ (p.energy*p.period)^3 := by
  have a := periodic_wirtinger p.period_pos (centerVec p) p.tangent
    (by simpa using Z_p p 0) (center_d p) p.tangent_continuous (center_zero p)
  have j : (∫ s in (0:ℝ)..p.period,‖p.tangent s‖^2)=p.period := by simp [p.tangent_unit]
  rw [j] at a
  have b : 4*π^2*inertia p≤p.period^3 := by unfold inertia r2;linarith only [a]
  unfold entropy
  linarith only [mul_le_mul_of_nonneg_left b (pow_nonneg (bending_pos p).le 3)]

variable (c : ForwardImmersion)

theorem bounded_iff (hf : c.IsNormalFEF) :
    (∃ C : ℝ,∀ᶠ t in atTop,entropy (profile c t) ≤ C) ↔ c.HasQuarterLengthBound := by
  constructor
  · rintro ⟨C,h⟩
    obtain ⟨T,r⟩ := eventually_atTop.mp (h.and (eventually_ge_atTop 0))
    have tn := (r T le_rfl).2
    obtain ⟨s,_,m⟩ := (isCompact_Icc (a:=0) (b:=T)).exists_isMaxOn (nonempty_Icc.mpr tn)
      (c.normalizedProduct_continuousOn.mono (Icc_subset_Ici_self))
    apply c.quarter_length_of_bounded_absoluteCurvature hf
    apply c.bounded_absoluteCurvature_of_bounded_energyLength
    refine ⟨max (c.normalizedProduct s) (√(2*C)),fun t ht => ?_⟩
    rcases le_total t T with l|l
    · exact (m (show t∈Icc 0 T from ⟨ht,l⟩)).trans (le_max_left ..)
    apply le_trans _ (le_max_right ..)
    apply le_sqrt_of_sq_le
    have q := entropy_lower (profile c t)
    rw [profile_E c ht,profile_period c ht] at q
    linarith only [q,(r t l).1]
  · intro h
    obtain ⟨M,m⟩ := c.bounded_energyLength_of_quarter_length hf h
    refine ⟨M^3/(4*π^2),?_⟩
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [le_div_iff₀ (by positivity : (0:ℝ)<4*π^2),mul_comm]
    apply (upper (profile c t)).trans
    rw [profile_E c ht,profile_period c ht]
    exact pow_le_pow_left₀ (mul_nonneg (c.energy_pos ht).le (c.length_pos ht).le) (m t ht) 3

theorem eventual_nonneg (hf : c.IsNormalFEF)
    (pos : ∀ᶠ t in atTop,0≤loss (profile c t)) : c.HasQuarterLengthBound := by
  obtain ⟨T,r⟩ := eventually_atTop.mp (pos.and (eventually_gt_atTop 0))
  have d (t : ℝ) (ht : t∈Ici T) := entropy_d c hf (r t ht).2
  have m : AntitoneOn (fun t => entropy (profile c t)) (Ici T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici T)
      (fun t ht => (d t ht).continuousAt.continuousWithinAt)
      (fun t ht => (d t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    intro t ht
    have a : t∈Ici T := interior_subset ht
    rw [(d t a).deriv]
    have k := moment_pos (profile c t)
    have y := (r t a).1
    exact mul_nonpos_of_nonpos_of_nonneg (by
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)) k.le) y
  exact (bounded_iff c hf).mp ⟨entropy (profile c T),eventually_atTop.mpr
    ⟨T,fun t ht => m self_mem_Ici ht ht⟩⟩

end BernoulliFlow

#print axioms BernoulliFlow.bounded_iff
#print axioms BernoulliFlow.eventual_nonneg
#print axioms BernoulliFlow.upper
