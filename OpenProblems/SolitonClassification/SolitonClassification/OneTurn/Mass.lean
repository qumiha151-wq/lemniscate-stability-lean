import SolitonClassification.OneTurn.ClosureCost
import SolitonClassification.OneTurn.LobeBounds

/-! # How much of one turn can be reversed? -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open ClosedSimilarity.Turning
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.OneTurn


open Minimum
variable {a b d l : ℝ} {k v A θ w : ℝ → ℝ}

theorem av_nn {f : ℝ → ℝ} (p : ∀ s,0 ≤ f s) : 0 ≤ av f := by
  rw [←mul_le_mul_iff_right₀ tp,←av_def,mul_zero]
  exact intervalIntegral.integral_nonneg_of_forall tp.le p

theorem avg_signs {c : ℝ} (ck : Continuous k) (m : av k=1) :
    av (fun t => k t+c*dip k t) = 1+c*av (dip k) := by
  rw [av_add ck ((dip_c ck).const_mul _),av_sm,m]

theorem hill_avg (ck : Continuous k) (m : av k=1) :
    av (hill k) = 1+av (dip k) := by
  rw [←one_mul (av (dip k)),←avg_signs (c:=1) ck m]
  apply av_eq
  intro t
  rcases le_total 0 (k t) with u|u
  · rw [hill_eq u,dip_zero u];ring
  rw [hill_zero u,dip_eq u];ring

theorem sign_sum (k : ℝ → ℝ) (x t : ℝ) :
    (k t+x*dip k t)^2=k t^2+(x^2-2*x)*dip k t^2 := by
  rcases le_total 0 (k t) with u|u
  · rw [dip_zero u];ring
  rw [dip_eq u];ring

theorem abs_avg (ck : Continuous k) (m : av k=1) :
    1+2*av (dip k) ≤ rms k := by
  have cd := dip_c ck
  have h := av_cs (f:=fun t => k t+2*dip k t) (ck.add (cd.const_mul (2:ℝ))) (continuous_const (y:=(1:ℝ)))
  simp only [mul_one,one_pow,av_c,avg_signs ck m] at h
  rw [av_eq (sign_sum k 2),av_add (by fun_prop) (by fun_prop),av_sm,←rsq] at h
  nlinarith only [h,rn k]

theorem priced_avg (ck : Continuous k) (s : Price k w d) :
    0.9316+2*(1.062*d-0.538*d^3+0.316*av (dip k)) ≤ rms k := by
  have cd := dip_c ck
  have cw := s.cw
  have h := av_cs (f:=fun t => k t+2*dip k t) (ck.add (cd.const_mul (2:ℝ))) cw
  have e (t : ℝ) : (k t+2*dip k t)*w t=k t*w t+2*(dip k t*w t) := by ring
  rw [av_eq e,av_add (by fun_prop) (by fun_prop),av_sm,
    av_eq (sign_sum k 2),av_add (by fun_prop) (by fun_prop),av_sm,←rsq,s.sq] at h
  have r := rn k
  have i : av (fun t => k t*w t)+2*av (fun t => dip k t*w t) ≤ rms k := by
    nlinarith only [h,r]
  linarith only [s.charge,s.cost,i]

theorem Control.half (h : Control k l d) (m : av k=1)
    (j : Jet k v A) (p : rms k ≤ 2) : d ≤ 1/2 := by
  linarith only [h.total j.ck j.pk,abs_avg j.ck m,p]

theorem Control.cut (h : Control k l d) (u : Lifted θ k 1) (j : Jet k v A)
    (p : rms k ≤ 2) : d < 0.416 := by
  have m := mean_one u j.ck
  have q := h.half m j p
  rcases h.hit with i|⟨a,b,x,y,r,mass⟩
  · rw [i];norm_num
  obtain ⟨w,s,_⟩ := r.price u j.ck j.pk x y mass h.nn q
  have wgt := priced_avg j.ck s
  by_contra! lo
  have i : 0 ≤ (d-0.416)*(1.378-0.538*(d^2+0.416*d+0.416^2)) := by
    apply mul_nonneg (by linarith only [lo])
    nlinarith only [lo,q]
  linarith only [wgt,p,h.total j.ck j.pk,i]

theorem Control.priced (h : Control k l d) (u : Lifted θ k 1) (j : Jet k v A)
    (p : rms k ≤ 2) (dl : 0 < d) :
    ∃ a b w,l ≤ a ∧ b ≤ l+tau ∧ Lobe k a b ∧ J a b (dip k)=d ∧
      Price k w d ∧ ∀ t∈Icc a b,1.09 ≤ w t := by
  obtain ⟨a,b,x,y,r,mass⟩ := h.hit.resolve_left dl.ne'
  obtain ⟨w,s,high⟩ := r.price u j.ck j.pk x y mass h.nn (h.half (mean_one u j.ck) j p)
  exact ⟨a,b,w,x,y,r,mass,s,high (h.cut u j p).le⟩

theorem Lobe.duration (r : Lobe k a b) (m : av k=1) (ck : Continuous k)
    (pk : Function.Periodic k tau) (e : b ≤ a+tau) (p : rms k ≤ 2) :
    (b-a)/tau ≤ 1-(1+av (dip k))^2/4 := by
  have ch := hill_c ck
  have ph := hill_p pk
  have t : J b (a+tau) (hill k) = 1+av (dip k) := by
    have u := J_join (a:=a) (b:=b) (c:=a+tau) ch
    rw [J_period a ph,(lobe_iff ck a b).mp r |>.2.2.2,zero_add,hill_avg ck m] at u
    exact u
  have z := J_cs e ch (continuous_const (y:=(1:ℝ)))
  simp only [mul_one,one_pow,t,J_c] at z
  have g : J b (a+tau) (fun s => hill k s^2) ≤ 4 := by
    have q := J_inside (a:=b) (b:=a+tau) (l:=a) r.ab le_rfl (f:=fun s => k s^2)
      (ck.pow 2) (pk.comp (· ^ 2)) (fun s => sq_nonneg _)
    apply le_trans (J_le e (f:=fun s => hill k s^2) (g:=fun s => k s^2) (ch.pow 2) (ck.pow 2) ?_)
    · rw [←rsq] at q
      nlinarith only [q,rn k,p]
    intro s _
    rcases le_total 0 (k s) with u|u
    · rw [hill_eq u]
    rw [hill_zero u];simpa only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] using
      sq_nonneg (k s)
  have i := mul_le_mul_of_nonneg_right g (div_nonneg (sub_nonneg.mpr e) tp.le)
  have k₁ : (a+tau-b)/tau = 1-(b-a)/tau := by field_simp [tp.ne'];ring
  linarith only [i,z,k₁]

theorem Lobe.high {H : ℝ} (r : Lobe k a b) (m : av k=1) (ck : Continuous k)
    (pk : Function.Periodic k tau) (e : b ≤ a+tau) (p : rms k ≤ 2)
    (mass : J a b (dip k)=d) (dn : 0 ≤ d) (ds : d ≤ av (dip k))
    (hn : 0 ≤ H) (h : H*(1-(1+d)^2/4) < d) :
    ∃ z ∈ Icc a b, H ≤ -k z := by
  by_contra! q
  have t := J_le r.ab (dip_c ck) (continuous_const (y:=H))
    (fun s hs => by rw [dip_eq (r.neg s hs)];exact (q s hs).le)
  rw [J_c,mass,div_eq_mul_inv] at t
  have n : (b-a)/tau ≤ 1-(1+d)^2/4 := by
    nlinarith only [r.duration m ck pk e p,dn,ds]
  rw [div_eq_mul_inv] at n
  linarith only [t,h,mul_le_mul_of_nonneg_left n hn]

end ClosedSimilarity.OneTurn

#print axioms ClosedSimilarity.OneTurn.Control.cut
#print axioms ClosedSimilarity.OneTurn.Control.priced
#print axioms ClosedSimilarity.OneTurn.Lobe.duration
#print axioms ClosedSimilarity.OneTurn.Lobe.high
