import SolitonClassification.Minimum.Force

/-! # Moment inequalities and one-turn rigidity -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open Real
open ClosedSimilarity.Turning
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Minimum

open LowBending.BendingSublevel

theorem split_moments {u v : ℝ → ℝ} (du : ∀ s,HasDerivAt u (v s) s)
    (cv : Continuous v) (pu : Function.Periodic u tau)
    (avg : (∫ s in (0:ℝ)..tau,u s)=0)
    (vp : 0 < (∫ s in (0:ℝ)..tau,u s^2)) :
    3*(tau*(∫ s in (0:ℝ)..tau,u s^4)/(∫ s in (0:ℝ)..tau,u s^2)^2)^2+
      4*π*(tau*(∫ s in (0:ℝ)..tau,u s^4)/(∫ s in (0:ℝ)..tau,u s^2)^2) ≤
      tau^2*(∫ s in (0:ℝ)..tau,v s^2)/(∫ s in (0:ℝ)..tau,u s^2) := by
  let V := ∫ s in (0:ℝ)..tau,u s^2
  let Q := ∫ s in (0:ℝ)..tau,v s^2
  let I₄ := ∫ s in (0:ℝ)..tau,u s^4
  have qp : 0≤Q := intervalIntegral.integral_nonneg_of_forall tp.le (fun s => sq_nonneg _)
  have pv := period_d pu du
  let A := ∫s in 0..tau,(max (u s) 0)^2
  let N := ∫s in 0..tau,(max (-u s) 0)^2
  let M := ∫s in 0..tau,max (u s) 0
  have gn:=periodic_split_fourth tp du cv pu pv avg
  change 3*I₄^2≤(A^3+N^3)*Q at gn
  obtain ⟨total,mass,nh⟩:=periodic_nash_pair tp du cv pu pv avg vp
  change V=A+N at total
  change M^2*(A+N)≤tau*(A*N) at mass
  rw [←total] at mass
  change (16*Real.pi^2/27)*(A^3+N^3)≤M^4*Q at nh
  have ap : 0≤A := intervalIntegral.integral_nonneg_of_forall tp.le (fun s=>sq_nonneg (max (u s) 0))
  have np : 0≤N := intervalIntegral.integral_nonneg_of_forall tp.le (fun s=>sq_nonneg (max (-u s) 0))
  exact OneTurnThreshold.combine_sign_moments tp vp qp ap np total mass gn nh

end ClosedSimilarity.Minimum

namespace ClosedSimilarity.Minimum

/-- Sharp Nash and fourth moment estimates on the two signs, expressed
with the same normalized measure as the harmonic decomposition. -/
theorem nash {k v a : ℝ → ℝ} (p : Jet k v a) (h : av k=1)
    (d : 0 < variance k) :
    3*(fourth k/variance k^2)^2+4*π*(fourth k/variance k^2) ≤
      tau^2*(rms v^2/variance k) := by
  let u (t : ℝ) := k t-1
  have du (t : ℝ) : HasDerivAt u (v t) t := (p.dk t).sub_const 1
  have pu : Function.Periodic u tau := p.pk.comp (fun x => x-1)
  have avg : (∫ t in (0:ℝ)..tau,u t)=0 := by
    rw [av_def];unfold u;rw [av_sub p.ck continuous_const,av_c,h];ring
  have m : (∫ t in (0:ℝ)..tau,u t^2)=tau*variance k := by
    rw [av_def,←rsq];rfl
  have n : (∫ t in (0:ℝ)..tau,u t^4)=tau*fourth k := av_def _
  have i := split_moments du p.cv pu avg (m.symm ▸ mul_pos tp d)
  have l : tau*(tau*fourth k)/(tau*variance k)^2=fourth k/variance k^2 := by
    field_simp [tp.ne']
  have j : tau^2*(tau*rms v^2)/(tau*variance k)=tau^2*(rms v^2/variance k) := by
    field_simp [tp.ne']
  rwa [m,n,l,av_def,←rsq,j] at i

theorem fourth_nn (k : ℝ → ℝ) : 0 ≤ fourth k := by
  apply div_nonneg _ tp.le
  exact intervalIntegral.integral_nonneg_of_forall tp.le (fun t => by positivity)

end ClosedSimilarity.Minimum

namespace ClosedSimilarity.Minimum

theorem base_lower : 197/5 ≤ tau^2 := by nlinarith [tl]

theorem exclude {d q I r : ℝ}
    (dp : 0<d) (cap : tau^2*d ≤ 74) (ip : 0 ≤ I)
    (rp : 0 ≤ r) (r1 : r ≤ 1) (hc : 32*r ≤ d*(1+3*r)^2)
    (hq : 4-3*r ≤ q/d) (hb : 2*(q+61/50*d) ≤ I)
    (hn : 3*(I/d^2)^2+4*π*(I/d^2) ≤ tau^2*(q/d)) : False := by
  have e := sq_nonneg tau
  have z : 0 ≤ I/d^2 := by positivity
  refine OneTurnThreshold.one_turn_exclusion (z:=I/d^2) (q:=tau^2*(q/d))
    (a:=61/50*tau^2) base_lower cap rp r1 ?_
      (mul_le_mul_of_nonneg_left hq e) (by linarith only [e]) z ?_ ?_
  · linarith only [mul_le_mul_of_nonneg_left hc e]
  · field_simp
    linarith only [mul_le_mul_of_nonneg_left hb e]
  · have p : 314/25 ≤ 4*π := by linarith only [pi_gt_d4]
    linarith only [hn,mul_le_mul_of_nonneg_right p z]

end ClosedSimilarity.Minimum

namespace ClosedSimilarity.Minimum

theorem rigid_rms {f : ℝ → ℝ} (cf : Continuous f) (pf : Function.Periodic f tau)
    (h : rms f^2=0) (s : ℝ) : f s=0 := by
  have m : (∫ t in (0:ℝ)..tau,f (t+s)^2)=0 := by
    rw [av_def,←rsq (fun t => f (t+s)),rms_shift pf,h,mul_zero]
  have i := continuous_nonneg_zero_of_integral_zero (f:=fun t => f (t+s)^2)
    tp (by fun_prop) (fun _ _ => sq_nonneg _) m 0 (left_mem_Icc.mpr tp.le)
  simpa using i

/-- A closed one-turn curve in this scale-invariant sublevel either has
constant curvature or has strictly negative bending-product variation. -/
theorem unit_rigidity {θ k v a : ℝ → ℝ} (p : Lifted θ k 1) (j : Jet k v a)
    (cap : tau^2*rms k^2 ≤ tau^2+74) (b : ball k a) (s : ℝ) : k s=1 := by
  have m := mean_one p j.ck
  rw [(test_data j.ck m).1] at cap
  have c : tau^2*variance k ≤ 74 := by linarith only [cap]
  have u : variance k ≤ 2 := by
    nlinarith only [c,base_lower,show 0 ≤ variance k from sq_nonneg _]
  rcases (show 0 ≤ variance k from sq_nonneg _).eq_or_lt with h|h
  · exact sub_eq_zero.mp (rigid_rms (j.ck.fun_sub continuous_const)
      (j.pk.comp (fun x => x-1)) h.symm s)
  obtain ⟨r,t,y,w,i⟩ := closed_gap p j.dk j.cv h
  exact (exclude h c (fourth_nn k) t y w i (joint j m u b) (nash j m h)).elim

end ClosedSimilarity.Minimum

#print axioms ClosedSimilarity.Minimum.split_moments
#print axioms ClosedSimilarity.Minimum.nash
#print axioms ClosedSimilarity.Minimum.fourth_nn
#print axioms ClosedSimilarity.Minimum.exclude
#print axioms ClosedSimilarity.Minimum.rigid_rms
#print axioms ClosedSimilarity.Minimum.unit_rigidity
