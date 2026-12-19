import SolitonClassification.OneTurn.Mass

/-! # The cost of both transitions without a first-hit construction -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open ClosedSimilarity.Turning
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.OneTurn


open Minimum
variable {a b d l c U H : ℝ} {k v A θ w : ℝ → ℝ}

def R (d : ℝ) := 4-18*d^2
theorem R_pos (dn : 0 ≤ d) (cap : d ≤ 0.416) : 0 < R d := by
  unfold R;nlinarith only [pow_le_pow_left₀ dn cap 2]

def errorSq (k w : ℝ → ℝ) (U c t : ℝ) := (hill k t+U*dip k t-c*w t)^2

theorem error_c (ck : Continuous k) (cw : Continuous w) (U c : ℝ) :
    Continuous (errorSq k w U c) := by
  have h := hill_c ck
  have i := dip_c ck
  unfold errorSq;fun_prop

theorem error_p (pk : Function.Periodic k tau) (pw : Function.Periodic w tau) (U c : ℝ) :
    Function.Periodic (errorSq k w U c) tau := by
  intro t;rw [errorSq,errorSq,hill_p pk t,dip_p pk t,pw t]

theorem error_nn (k w : ℝ → ℝ) (U c t : ℝ) : 0 ≤ errorSq k w U c t := sq_nonneg _

def ramp (U c x : ℝ) := max (1.09*c-U*x) 0
theorem ramp_c (U c : ℝ) : Continuous (ramp U c) := by unfold ramp;fun_prop

theorem ramp_area {M : ℝ} (hn : 0 ≤ H) (mh : H ≤ M) :
    (2*c*1.09*H-U*H^2)/tau ≤ 2*J 0 M (ramp U c) := by
  have z := J_le hn (f:=fun x => 1.09*c-U*x) (by fun_prop) (ramp_c U c)
    (fun _ _ => le_max_left _ _)
  have i := J_nn mh (f:=ramp U c) (fun _ _ => le_max_right _ _)
  have e : J 0 H (fun x => 1.09*c-U*x)=(1.09*c*H-U*H^2/2)/tau := by
    rw [J_sub continuous_const (by fun_prop),J_c,J_mul,J,integral_id]
    ring
  rw [e] at z
  have w := J_join (a:=0) (b:=H) (c:=M) (ramp_c U c)
  rw [show (2*c*1.09*H-U*H^2)/tau=2*((1.09*c*H-U*H^2/2)/tau) by ring]
  linarith only [z,i,w]

theorem ramp_bound (hc : 0 ≤ c) (low : ∀ s∈Icc a b,1.09 ≤ w s)
    (p : Lobe k a b) (U : ℝ) (t : ℝ) (ht : t∈Icc a b) :
    ramp U c (-k t)^2 ≤ errorSq k w U c t := by
  rw [errorSq,hill_zero (p.neg t ht),dip_eq (p.neg t ht),zero_add]
  rcases le_total 0 (1.09*c-U*(-k t)) with h|h
  · rw [ramp,max_eq_left h,←neg_sq (U*(-k t)-c*w t)]
    apply pow_le_pow_left₀ h
    linarith only [mul_le_mul_of_nonneg_left (low t ht) hc]
  rw [ramp,max_eq_right h,zero_pow (by decide : (2:ℕ)≠0)]
  exact sq_nonneg _

theorem Control.transition (f : Control k l d) (j : Jet k v A)
    (i : l ≤ a) (e : b ≤ l+tau) (p : Lobe k a b)
    (cw : Continuous w) (pw : Function.Periodic w tau)
    (low : ∀ t∈Icc a b,1.09 ≤ w t)
    (hc : 0 ≤ c) (hn : 0 ≤ H) (top : U*H ≤ 1.09*c)
    (hi : ∃ z ∈ Icc a b,H ≤ -k z) :
    ((2*c*1.09*H-U*H^2)/tau)^2 ≤ av (errorSq k w U c)*av (slopeMass k A) := by
  obtain ⟨z,hz,m⟩ := hi
  have r : 0 ≤ J 0 (-k z) (ramp U c) := J_nn (hn.trans m) (fun _ _ => le_max_right _ _)
  have cq := error_c j.ck cw U c
  have y := p.traverse j hz (ramp_c U c) r cq (ramp_bound hc low p U)
  have nn : 0 ≤ (2*c*1.09*H-U*H^2)/tau :=
    div_nonneg (by linarith only [mul_le_mul_of_nonneg_right top hn,mul_nonneg hc hn]) tp.le
  exact (pow_le_pow_left₀ nn (ramp_area hn m) 2).trans (y.trans (mul_le_mul
    (J_inside i e cq (error_p j.pk pw U c) (error_nn k w U c))
    (f.compare j i e p) (p.deriv_nn j) (av_nn (error_nn k w U c))))

def priceFloor (d H U c : ℝ) := (2*c*1.09*H-U*H^2)^2*R d/159

theorem transition_algebra {B Q N : ℝ} (rn : 0 ≤ R d) (bn : 0 ≤ B) (hq : R d*Q ≤ 4.008)
    (k : (N/tau)^2 ≤ B*Q) : N^2*R d/159 ≤ B := by
  rw [div_pow,div_le_iff₀ (sq_pos_of_pos tp)] at k
  have i := mul_le_mul_of_nonneg_right k rn
  have y : 4.008*tau^2 ≤ 159 := by nlinarith only [pow_le_pow_left₀ tp.le tu 2]
  have p := mul_le_mul_of_nonneg_left hq (show 0 ≤ B*tau^2 by positivity)
  linarith only [i,p,mul_le_mul_of_nonneg_right y bn]

theorem Control.floor (f : Control k l d) (u : Lifted θ k 1) (j : Jet k v A)
    (p : rms k ≤ 2) (dl : 0 < d) (q : R d*av (slopeMass k A) ≤ 4.008)
    (hc : 0 ≤ c) (hn : 0 ≤ H) (top : U*H ≤ 1.09*c)
    (hit : H*(1-(1+d)^2/4) < d) :
    ∃ w,Price k w d ∧ priceFloor d H U c ≤ av (errorSq k w U c) := by
  obtain ⟨a,b,w,i,e,r,mass,s,low⟩ := f.priced u j p dl
  have ba := e.trans (add_le_add_left i tau)
  have z := r.high (mean_one u j.ck) j.ck j.pk ba p mass dl.le (f.total j.ck j.pk) hn hit
  exact ⟨w,s,transition_algebra (R_pos dl.le (f.cut u j p).le).le
    (av_nn (error_nn k w U c)) q (f.transition j i e r s.cw s.pw low hc hn top z)⟩

end ClosedSimilarity.OneTurn

#print axioms ClosedSimilarity.OneTurn.ramp_area
#print axioms ClosedSimilarity.OneTurn.Control.transition
#print axioms ClosedSimilarity.OneTurn.Control.floor
