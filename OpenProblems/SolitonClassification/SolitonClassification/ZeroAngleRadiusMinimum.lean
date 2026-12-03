import SolitonClassification.ZeroAngleRadialResponse
import Mathlib.Analysis.Calculus.LocalExtr.Basic

noncomputable section
namespace ClosedSimilarity.AxisReturn.ZeroAngle
open Set Metric Filter SolitonClassification.Rotating
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def supportSquare (t s : ℝ) := shotState (t,s) 2^2+shotState (t,s) 3^2

theorem physical_duration (t : ℝ) : 0<realBranch t 2 ∧ realBranch t 2<5 := by
  have hu:=(branch_spec (clipAngle t)).1
  have h : ‖realBranch t-center‖≤radius := by simpa only [mem_closedBall,dist_eq_norm,realBranch] using hu
  have a:=(norm_le_pi_norm (realBranch t-center) 2).trans h
  change |realBranch t 2-4.3391787008426892|≤radius at a
  norm_num [abs_le,radius] at a
  exact ⟨positive_time hu,by linarith [a.2]⟩

theorem supportSquare_derivative {t s : ℝ} (hs : s∈Icc 0 (realBranch t 2)) :
    HasDerivAt (supportSquare t) (2*shotState (t,s) 3) s := by
  have hu:=(branch_spec (clipAngle t)).1
  have tube : rotatingTrajectory (seed (realBranch t)) s∈outerTube :=
    outerTube_of_margin (track_tube wide_track hu hs) (by simp [realBranch])
  have d:=rotatingTrajectory_derivative (seed (realBranch t)) s
  rw [clippedField_eq tube] at d
  let x:=shotState (t,s)
  have p : HasDerivAt (fun z=>shotState (t,z) 2) (-x 0*x 3) s := hasDerivAt_pi.mp d 2
  have q : HasDerivAt (fun z=>shotState (t,z) 3) (1+x 0*x 2) s := hasDerivAt_pi.mp d 3
  apply ((p.pow 2).add (q.pow 2)).congr_deriv
  change 2*x 2^(2-1)*(-x 0*x 3)+2*x 3^(2-1)*(1+x 0*x 2)=2*x 3
  ring

theorem bernoulli_only_crossing {s : ℝ} (hs : s∈Icc 0 (realBranch 0 2)) :
    supportSquare 0 s=0 ↔ s=centerTime := by
  have pq : supportSquare 0 centerTime=0 := by simp [supportSquare,bernoulli_midpoint_support]
  refine ⟨fun e=>?_,fun h=>h ▸ pq⟩
  let u:=realBranch 0
  have z : (clipAngle 0).val=0 := by norm_num [clipAngle,radius]
  have hz : residual 0 u=0 := z ▸ (branch_spec (clipAngle 0)).2.1
  have hu:= (branch_spec (clipAngle 0)).1
  have form:=Bernoulli.exact_zero_parameters center_track wide_track hu hz
  change u=Bernoulli.parameters (u 2) at form
  have pk (a : ℝ) : shotState (0,a) 2= -5/18*(rotatingK (seed u) a)^3 := by
    change rotatingTrajectory (seed u) a 2= -5/18*(rotatingTrajectory (seed u) a 0)^3
    generalize hL : u 2=L at form
    rw [form,Bernoulli.trajectory];rfl
  have kzero (a : ℝ) (zero : supportSquare 0 a=0) : rotatingK (seed u) a=0 := by
    have pp : shotState (0,a) 2=0 := by
      unfold supportSquare at zero
      nlinarith [sq_nonneg (shotState (0,a) 3),sq_nonneg (shotState (0,a) 2)]
    rw [pk] at pp
    rcases mul_eq_zero.mp pp with f|g
    · norm_num at f
    · exact pow_eq_zero_iff (by decide : (3:ℕ)≠0) |>.mp g
  obtain ⟨i,_,_,_,uniq⟩:=branch_half_inflection (clipAngle 0)
  have m:=physical_duration 0
  have hi : centerTime∈Icc 0 (realBranch 0 2) := by unfold centerTime;constructor <;> linarith [m.1]
  exact (uniq s hs (kzero s e)).trans (uniq centerTime hi (kzero _ pq)).symm

theorem realBranch_continuous : Continuous realBranch := by
  apply branch_lipschitz.continuous.comp
  apply Continuous.subtype_mk
  exact continuous_const.min (continuous_const.max continuous_id)

private def capTime (s : ℝ) := max 0 (min 5 s)
private theorem capTime_eq {s : ℝ} (hs : s∈Icc 0 5) : capTime s=s := by simp [capTime,hs.1,hs.2]
private def compactSquare (p : ℝ×ℝ) := supportSquare p.2 (capTime p.1)

private theorem continuous_compactSquare : Continuous compactSquare := by
  have cap : Continuous capTime := continuous_const.max (continuous_const.min continuous_id)
  have inn : Continuous (fun p : ℝ×ℝ=>(capTime p.1,seed (realBranch p.2))) := by
    simpa only [Function.comp_def,seedMap_apply] using!
      (cap.comp continuous_fst).prodMk (seedMap.continuous.comp (realBranch_continuous.comp continuous_snd))
  have bounds (p : ℝ×ℝ) : (capTime p.1,seed (realBranch p.2))∈Icc 0 5 ×ˢ (univ : Set State) :=
    ⟨⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩,mem_univ _⟩
  have flow:= (supportFlow_joint_lipschitz 1 (by norm_num) 5).continuousOn.comp_continuous inn bounds
  have part (j : Fin 6) : Continuous (fun p : ℝ×ℝ=>shotState (p.2,capTime p.1) j) :=
    (continuous_apply j).comp flow
  exact (part 2).pow 2 |>.add ((part 3).pow 2)

private def minAlternative (s : ℝ→ℝ) (p : ℝ×ℝ) :=
  realBranch p.2 2<p.1 ∨ compactSquare (s p.2,p.2)<compactSquare p ∨
    (0<p.1 ∧ p.1<realBranch p.2 2 ∧ (shotState (p.2,p.1) 3=0 ↔ s p.2=p.1))

private theorem midpoint_inside : 0<centerTime ∧ centerTime<realBranch 0 2 := by
  have h:= (physical_duration 0).1
  unfold centerTime
  constructor <;> linarith

private theorem swapped_neighborhood {s L : ℝ→ℝ} {x : ℝ} {Q : ℝ×ℝ→ℝ}
    (h : ∀ᶠp : ℝ×ℝ in 𝓝 ((0:ℝ),x), Q p=0 ↔ s p.1=p.2) (lc : Continuous L) (h0 : 0<x) (hx : x<L 0) :
    ∀ᶠp : ℝ×ℝ in 𝓝 (x,(0:ℝ)), 0<p.1 ∧ p.1<L p.2 ∧ (Q (p.2,p.1)=0 ↔ s p.2=p.1) := by
  have l : ContinuousAt (fun p : ℝ×ℝ=>L p.2) (x,0) := (lc.comp continuous_snd).continuousAt
  have t : ContinuousAt (fun p : ℝ×ℝ=>p.1) (x,0) := continuous_fst.continuousAt
  have swap : Tendsto (fun p : ℝ×ℝ=>(p.2,p.1)) (𝓝 (x,0)) (𝓝 (0,x)) :=
    (continuous_snd.prodMk continuous_fst).continuousAt
  exact (continuousAt_const.eventually_lt t h0).and ((t.eventually_lt l hx).and (swap h))

private theorem alternative_at_mid {s : ℝ→ℝ}
    (near : ∀ᶠp : ℝ×ℝ in 𝓝 (0,centerTime), shotState p 3=0 ↔ s p.1=p.2) :
    ∀ᶠp : ℝ×ℝ in 𝓝 (centerTime,0), minAlternative s p := by
  have l : Continuous (fun θ=>realBranch θ 2) := (continuous_apply 2).comp realBranch_continuous
  exact (swapped_neighborhood near l midpoint_inside.1 midpoint_inside.2).mono fun _ h=>Or.inr (Or.inr h)

private theorem compactSquare_pos {r : ℝ} (hr : r∈Icc 0 5) (hL : r≤realBranch 0 2) (mid : r≠centerTime) :
    0<compactSquare (r,0) := by
  change 0<supportSquare 0 (capTime r)
  rw [capTime_eq hr]
  exact lt_of_le_of_ne (by unfold supportSquare;positivity)
    (fun eq=>mid ((bernoulli_only_crossing ⟨hr.1,hL⟩).mp eq.symm))

private theorem compactSquare_start {s : ℝ→ℝ} (val : s 0=centerTime) : compactSquare (s 0,0)=0 := by
  change supportSquare 0 (capTime (s 0))=0
  rw [val,capTime_eq ⟨midpoint_inside.1.le,midpoint_inside.2.le.trans (physical_duration 0).2.le⟩]
  simp [supportSquare,bernoulli_midpoint_support]

private theorem alternative_away {s : ℝ→ℝ} (val : s 0=centerTime) (ds : ContinuousAt s 0)
    {r : ℝ} (hr : 0<compactSquare (r,0)) : ∀ᶠp : ℝ×ℝ in 𝓝 (r,0), minAlternative s p := by
  have proj : ContinuousAt (fun p : ℝ×ℝ=>p.2) (r,(0:ℝ)) := continuous_snd.continuousAt
  have arg : ContinuousAt (fun p : ℝ×ℝ=>s p.2) (r,0) := ds.tendsto.comp proj
  have cs : ContinuousAt (fun p : ℝ×ℝ=>compactSquare (s p.2,p.2)) (r,0) :=
    continuous_compactSquare.continuousAt.comp (arg.prodMk proj)
  have cmp : compactSquare (s 0,0)<compactSquare (r,0) := by rw [compactSquare_start val];exact hr
  exact (cs.eventually_lt continuous_compactSquare.continuousAt cmp).mono fun p h=>Or.inr (Or.inl h)

private theorem alternative_near {s : ℝ→ℝ} (val : s 0=centerTime) (ds : ContinuousAt s 0)
    (near : ∀ᶠp : ℝ×ℝ in 𝓝 (0,centerTime), shotState p 3=0 ↔ s p.1=p.2)
    (r : ℝ) (hr : r∈Icc 0 5) : ∀ᶠp : ℝ×ℝ in 𝓝 (r,0), minAlternative s p := by
  by_cases far : realBranch 0 2<r
  · have l : ContinuousAt (fun p : ℝ×ℝ=>realBranch p.2 2) (r,0) :=
      ((continuous_apply 2).comp (realBranch_continuous.comp continuous_snd)).continuousAt
    have t : ContinuousAt (fun p : ℝ×ℝ=>p.1) (r,0) := continuous_fst.continuousAt
    exact (l.eventually_lt t far).mono fun p h=>Or.inl h
  by_cases mid : r=centerTime
  · rw [mid];exact alternative_at_mid near
  · exact alternative_away val ds (compactSquare_pos hr (le_of_not_gt far) mid)

private theorem uniform_on_times {E : ℝ×ℝ→Prop}
    (rows : ∀r∈Icc 0 5,∀ᶠp : ℝ×ℝ in 𝓝 (r,0), E p) :
    ∀ᶠθ : ℝ in 𝓝 0,∀m∈Icc 0 5,E (m,θ) := by
  have wide : ∀ᶠp in (𝓝ˢ (Icc (0:ℝ) 5)) ×ˢ (𝓝 (0:ℝ)), E p :=
    isCompact_Icc.mem_nhdsSet_prod_of_forall (fun r hr=>by rw [←nhds_prod_eq]; exact rows r hr)
  obtain ⟨a,ha,b,hb,grid⟩:=eventually_prod_iff.mp wide
  exact hb.mono (fun _ h m hm=>grid (subset_of_mem_nhdsSet ha hm) h)

private theorem critical_minima {s : ℝ→ℝ} (val : s 0=centerTime) (ds : ContinuousAt s 0)
    (near : ∀ᶠp : ℝ×ℝ in 𝓝 (0,centerTime), shotState p 3=0 ↔ s p.1=p.2) :
    ∀ᶠθ : ℝ in 𝓝 0, ∀m∈Icc 0 (realBranch θ 2),
      IsMinOn (supportSquare θ) (Icc 0 (realBranch θ 2)) m → s θ=m := by
  have lc : Continuous (fun θ=>realBranch θ 2) := (continuous_apply 2).comp realBranch_continuous
  have sI : ∀ᶠθ in 𝓝 0,0<s θ ∧ s θ<realBranch θ 2 :=
    (continuousAt_const.eventually_lt ds (show 0<s 0 by rw [val];exact midpoint_inside.1)).and
      (ds.eventually_lt lc.continuousAt (show s 0<realBranch 0 2 by rw [val];exact midpoint_inside.2))
  filter_upwards [uniform_on_times (alternative_near val ds near),sI] with θ row stat
  intro m hm hmin
  have bound:=physical_duration θ
  have m5 : m∈Icc 0 5 := ⟨hm.1,hm.2.trans bound.2.le⟩
  have s5 : s θ∈Icc 0 5 := ⟨stat.1.le,stat.2.le.trans bound.2.le⟩
  rcases row m m5 with bad|bad|good
  · exact False.elim ((not_lt_of_ge hm.2) bad)
  · change supportSquare θ (capTime (s θ))<supportSquare θ (capTime m) at bad
    rw [capTime_eq s5,capTime_eq m5] at bad
    exact False.elim ((not_lt_of_ge (hmin ⟨stat.1.le,stat.2.le⟩)) bad)
  · have mins:=hmin.isLocalMin (Icc_mem_nhds good.1 good.2.1)
    have critical:=mins.hasDerivAt_eq_zero (supportSquare_derivative hm)
    exact good.2.2.mp (by linarith)

/-- The attained smallest radius on the complete initial half-arc has strictly
positive first-order response to the magnitude of the target angle. -/
theorem minimum_radius_linear :
    ∃s : ℝ→ℝ, ∃c : ℝ, s 0=centerTime ∧ 1/3<c ∧ c<1/2 ∧
      (∀ᶠθ in 𝓝 (0:ℝ), s θ∈Icc 0 (realBranch θ 2) ∧ shotState (θ,s θ) 3=0 ∧
        IsMinOn (supportSquare θ) (Icc 0 (realBranch θ 2)) (s θ) ∧
        ∀m∈Icc 0 (realBranch θ 2), supportSquare θ m=supportSquare θ (s θ) → m=s θ) ∧
      Tendsto (fun θ=>Real.sqrt (supportSquare θ (s θ))/|θ|) (𝓝[≠] 0) (𝓝 c) := by
  obtain ⟨s,c,val,dc,lo,hi,near,along,der⟩:=central_radial_response
  have mins:=critical_minima val dc.continuousAt near
  refine ⟨s,c,val,lo,hi,?_,?_⟩
  · filter_upwards [mins,along] with θ minim zero
    have span:=physical_duration θ
    obtain ⟨m,hm,hmin⟩:=isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr span.1.le)
      (fun t ht=>(supportSquare_derivative ht).continuousAt.continuousWithinAt)
    have me:=minim m hm hmin
    rw [←me] at hm hmin
    refine ⟨hm,zero,hmin,?_⟩
    intro z hz eq
    exact (minim z hz fun t ht=>eq ▸ hmin ht).symm
  · have p0 : shotState (0,s 0) 2=0 := val ▸ bernoulli_midpoint_support.1
    have lim:=der.tendsto_slope.abs
    have hc : 0<c := by linarith
    rw [abs_of_pos hc] at lim
    refine lim.congr' ?_
    filter_upwards [nhdsWithin_le_nhds along] with θ hz
    simp [slope_def_field,p0,abs_div,supportSquare,hz,Real.sqrt_sq_eq_abs]

#print axioms minimum_radius_linear
#print axioms bernoulli_only_crossing
end ClosedSimilarity.AxisReturn.ZeroAngle
