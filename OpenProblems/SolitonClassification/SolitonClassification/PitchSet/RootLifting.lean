import SolitonClassification.PitchSet.EndpointPower

/-! # Analytic lifting of real roots after power substitution -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Preparation.PitchSet

section
open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting
open ClosedSimilarity.Families

open Polynomial
variable {n m d : ℕ} {P : ℝ → Polynomial ℝ} {p : Polynomial ℝ}
    {f g : ℝ → ℝ} {b : ℝ}

theorem no_two_limits (c : ∀ᶠ t in 𝓝[>] (0:ℝ),ContinuousAt f t)
    (a : Family 0 P) (z : P 0≠0) (e : ∀ᶠ t in 𝓝[>] (0:ℝ),(P t).eval (f t)=0)
    {x y : ℝ} (u : MapClusterPt x (𝓝[>] 0) f) (v : MapClusterPt y (𝓝[>] 0) f) : y≤x := by
  by_contra! h
  apply Ioo_infinite h
  apply (finite_setOfPred_isRoot z).subset
  intro r j
  change (P 0).eval r=0
  by_contra k
  have b : ContinuousAt (fun t => (P t).eval r) 0 :=
    (a.joint.self_of_nhds r).continuousAt.tendsto.comp
      (show Tendsto (fun t : ℝ => (t,r)) (𝓝 0) (𝓝 (0,r)) from
        tendsto_id.prodMk_nhds tendsto_const_nhds)
  obtain ⟨δ,d,o⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (c.and (e.and ((b.eventually_ne k).filter_mono nhdsWithin_le_nhds)))
  have s := Ioo_mem_nhdsGT (show (0:ℝ)<δ from d)
  obtain ⟨i,w,t⟩ := ((mapClusterPt_iff_frequently.mp u _ (gt_mem_nhds j.1)).and_eventually
    (eventually_mem_set.mpr s)).exists
  obtain ⟨l,p,q⟩ := ((mapClusterPt_iff_frequently.mp v _ (lt_mem_nhds j.2)).and_eventually
    (eventually_mem_set.mpr s)).exists
  have g : ContinuousOn f (Ioo 0 δ) := fun _ k => (o k).1.continuousWithinAt
  obtain ⟨x,h,rfl⟩ := isPreconnected_Ioo.intermediate_value t q g
    (show r∈Icc (f i) (f l) from ⟨le_of_lt w,le_of_lt p⟩)
  exact (o h).2.2 (o h).2.1

theorem root_limit (c : ∀ᶠ t in 𝓝[>] (0:ℝ),ContinuousAt f t)
    (a : Family 0 P) (z : P 0≠0) (e : ∀ᶠ t in 𝓝[>] (0:ℝ),(P t).eval (f t)=0)
    {K : Set ℝ} (k : IsCompact K) (h : ∀ᶠ t in 𝓝[>] (0:ℝ),f t∈K) :
    ∃ b,Tendsto f (𝓝[>] 0) (𝓝 b) := by
  obtain ⟨x,_,j⟩ := k.exists_mapClusterPt (u:=f) (f:=𝓝[>] 0) (le_principal_iff.mpr h)
  exact ⟨x,k.tendsto_nhds_of_unique_mapClusterPt h fun _ _ s =>
    le_antisymm (no_two_limits c a z e j s) (no_two_limits c a z e s j)⟩

end

/-! ## Powers, analytic shifts and bounded rescaled roots -/

section
open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting
open ClosedSimilarity.Families

open Polynomial
variable {n m d : ℕ} {P : ℝ → Polynomial ℝ} {p : Polynomial ℝ}
    {f g : ℝ → ℝ} {b : ℝ}
variable {u : ℝ → Space n}

theorem scaled_limit (v : 0<n) (a : AnalyticAt ℝ u 0)
    (c : ∀ᶠ t in 𝓝[>] (0:ℝ),ContinuousAt f t)
    (e : ∀ᶠ t in 𝓝[>] (0:ℝ),remainder (u t) (f t)=0) :
    ∃ b,Tendsto f (𝓝[>] 0) (𝓝 b) := by
  let M (t : ℝ) := 1+∑ i,|u t i|
  have h : ContinuousAt M 0 := by
    have hh : Continuous (fun x : Space n => 1+∑ i,|x i|) := by fun_prop
    exact hh.continuousAt.comp a.continuousAt
  have k : ∀ᶠ t in 𝓝[>] (0:ℝ),f t∈Icc (-(M 0+1)) (M 0+1) := by
    filter_upwards [e,(h.eventually (gt_mem_nhds (lt_add_one (M 0)))).filter_mono
      nhdsWithin_le_nhds] with t l j
    exact abs_le.mp ((root_estimate v _ l).trans (le_of_lt j))
  exact root_limit c (weier_family a) (weier_ne u 0)
    (e.mono fun t l => by rw [weier_eval];exact l) isCompact_Icc k

theorem lifted_add (h : Lifted f b) (a : AnalyticAt ℝ g 0) :
    Lifted (fun x => f x+g x) (b+g 0) := by
  obtain ⟨d,p,v,c,e,y⟩ := h
  have w : AnalyticAt ℝ (fun x : ℝ => x^d) 0 := analyticAt_id.pow d
  refine ⟨d,p,fun x => v x+g (x^d),c.add (a.comp_of_eq w (zero_pow p.ne')),
    by simp only [zero_pow p.ne',e],?_⟩
  exact y.mono fun _ r => congrArg (·+_) r

theorem lifted_scale {r : ℕ} (a : 0<d) (j : 0<r)
    (h : Lifted (fun t => f (t^d)/t^r) b) : Lifted f 0 := by
  obtain ⟨m,v,w,c,_,e⟩ := h
  have y : AnalyticAt ℝ (fun t : ℝ => (t^m)^r) 0 :=
    (show AnalyticAt ℝ (fun t : ℝ => t^m) 0 from analyticAt_id.pow m).pow r
  refine ⟨m*d,Nat.mul_pos v a,fun t => w t*(t^m)^r,c.mul y,
    by simp only [zero_pow v.ne',zero_pow j.ne',mul_zero],?_⟩
  filter_upwards [e,self_mem_nhdsWithin] with t k l
  rw [k,div_mul_cancel₀ _ (pow_pos (pow_pos (show 0<t from l) _) _).ne',pow_mul]

end

/-! ## Real analytic lifting up to the endpoint of an ordered root -/

section
open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting
open ClosedSimilarity.Families

open Polynomial
variable {n m d : ℕ} {P : ℝ → Polynomial ℝ} {p : Polynomial ℝ}
    {f g : ℝ → ℝ} {b : ℝ}
variable {u : ℝ → Space n}

theorem monic_lift (v : 0<n) (a : AnalyticAt ℝ u 0) (k : u 0=0)
    (c : ∀ᶠ t in 𝓝[>] (0:ℝ),ContinuousAt f t)
    (e : ∀ᶠ t in 𝓝[>] (0:ℝ),remainder (u t) (f t)=0) : Lifted f 0 := by
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    obtain ⟨s,w,l,y,A,U,C,T⟩ := center a k
    let g (t : ℝ) := f t-s t
    have z : ∀ᶠ t in 𝓝[>] (0:ℝ),remainder (w t) (g t)=0 := by
      filter_upwards [e] with t h
      rwa [T,show g t+s t=f t by simp [g]]
    suffices j : Lifted g 0 by
      simpa [g,y] using lifted_add j l
    by_cases b : ∀ᶠ t in 𝓝 (0:ℝ),w t=0
    · refine ⟨1,zero_lt_one,fun _ => 0,analyticAt_const,rfl,?_⟩
      filter_upwards [z,b.filter_mono nhdsWithin_le_nhds] with t h i
      rw [remainder,i,map_zero,sub_zero] at h
      rw [pow_one];exact (eq_zero_of_pow_eq_zero h).symm
    obtain ⟨d,r,W,D,R,F,q,B,H⟩ := rescale_coeff A U C b
    let h (t : ℝ) := g (t^d)/t^r
    have cont : ∀ᶠ t in 𝓝[>] (0:ℝ),ContinuousAt h t := by
      have K := c.and (l.eventually_analyticAt.filter_mono nhdsWithin_le_nhds)
      filter_upwards [(positive_power D).eventually K,self_mem_nhdsWithin] with t j p
      have u : ContinuousAt (fun t : ℝ => t^d) t := continuousAt_id.pow _
      have j' : ContinuousAt g (t^d) := j.1.sub j.2.continuousAt
      have g' : ContinuousAt (fun x : ℝ => g (x^d)) t := j'.comp (f:=fun x : ℝ => x^d) u
      exact g'.div (show ContinuousAt (fun x : ℝ => x^r) t from continuousAt_id.pow _)
        (pow_pos (show 0<t from p) _).ne'
    have root : ∀ᶠ t in 𝓝[>] (0:ℝ),remainder (W t) (h t)=0 := by
      filter_upwards [H,(positive_power D).eventually z,self_mem_nhdsWithin] with t b e j
      exact rescale_root j b e
    obtain ⟨x,X⟩ := scaled_limit v F cont root
    obtain ⟨m,t,o,u,i,j,s⟩ := local_factor (weier_family F) (weier_ne W 0) X
      (root.mono fun _ e => by rwa [weier_eval])
    have d' := strict_drop v B q o
    have k := ih m d' t i j (f:=fun t => h t-x)
      (cont.mono fun _ e => e.sub continuousAt_const) s
    have p : Lifted h x := by
      simpa using lifted_add k (show AnalyticAt ℝ (fun _ : ℝ => x) 0 from analyticAt_const)
    exact lifted_scale D R p

theorem root_lift (a : Family 0 P) (z : P 0≠0)
    (c : ∀ᶠ t in 𝓝[>] (0:ℝ),ContinuousAt f t) (h : Tendsto f (𝓝[>] 0) (𝓝 b))
    (e : ∀ᶠ t in 𝓝[>] (0:ℝ),(P t).eval (f t)=0) : Lifted f b := by
  obtain ⟨_,d,_,u,A,U,T⟩ := local_factor a z h e
  have l := monic_lift d A U (f:=fun t => f t-b)
    (c.mono fun _ e => e.sub continuousAt_const) T
  simpa using lifted_add l (show AnalyticAt ℝ (fun _ : ℝ => b) 0 from analyticAt_const)

end

end ClosedSimilarity.Preparation.PitchSet

#print axioms ClosedSimilarity.Preparation.PitchSet.root_limit
#print axioms ClosedSimilarity.Preparation.PitchSet.monic_lift
#print axioms ClosedSimilarity.Preparation.PitchSet.root_lift
