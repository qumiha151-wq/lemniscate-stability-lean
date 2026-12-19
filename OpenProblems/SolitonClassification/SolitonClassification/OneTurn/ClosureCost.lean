import SolitonClassification.OneTurn.Weight

/-! # Angular area of a reversed arc and the closure constraint -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open ClosedSimilarity.Turning
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.OneTurn


open Minimum
variable {a b c d l : ℝ} {k θ w : ℝ → ℝ}

theorem small_arc (dn : 0 ≤ d) (cap : d ≤ 1/2) :
    1.378*d-0.538*d^3 ≤ J (-(π*d)) (π*d) weight := by
  have q := mul_nonneg pi_pos.le dn
  have h := J_le (show -(π*d) ≤ π*d by linarith only [q])
    (f:=fun x => 1.378-0.1635*x^2) (by fun_prop) weight_c (by
      intro t ht
      exact quadratic ((abs_le.mpr ht).trans (by linarith only [mul_le_mul_of_nonneg_left cap pi_pos.le])))
  have i : J (-(π*d)) (π*d) (fun x => 1.378-0.1635*x^2)=
      1.378*d-0.0545*π^2*d^3 := by
    rw [J_sub continuous_const (by fun_prop),J_c,J_mul,J,integral_pow,tau]
    norm_num
    field_simp [pi_pos.ne']
    ring
  rw [i] at h
  have m : π ≤ 3.1416 := by have y := tu;unfold tau at y;linarith only [y]
  have n : 0.0545*π^2 ≤ 0.538 := by nlinarith only [m,pi_pos]
  linarith only [h,mul_le_mul_of_nonneg_right n (pow_nonneg dn 3)]

def view (θ : ℝ → ℝ) (c s : ℝ) := weight (θ s-c)

theorem view_c (p : Lifted θ k 1) (c : ℝ) : Continuous (view θ c) :=
  weight_c.comp ((cont p.d).sub continuous_const)
theorem view_p (p : Lifted θ k 1) (c : ℝ) : Function.Periodic (view θ c) tau := by
  intro x
  rw [view,view,p.inc,one_mul,add_sub_right_comm,weight_p _]

theorem view_sq (p : Lifted θ k 1) (c : ℝ) : av (fun t => view θ c t^2)=1 := by
  have ct := cont p.d
  have e (t : ℝ) : view θ c t^2=1+0.9*(cos c*cos (θ t)+sin c*sin (θ t)) := by
    rw [view,weight_sq,cos_sub];ring
  rw [av_eq e,av_add continuous_const (by fun_prop),av_c,av_sm,av_add (by fun_prop)
      (by fun_prop),av_sm,av_sm,p.x,p.y]
  ring

theorem view_charge (p : Lifted θ k 1) (ck : Continuous k) (c : ℝ) :
    av (fun t => k t*view θ c t) = av weight := by
  have h := intervalIntegral.integral_comp_mul_deriv (a:=0) (b:=tau)
    (fun t _ => (p.d t).sub_const c) ck.continuousOn weight_c
  simp only [Function.comp_apply] at h
  have i : θ tau-c=θ 0-c+tau := by have q := p.inc 0;rw [zero_add] at q;linarith only [q]
  rw [i,weight_p.intervalIntegral_add_eq _ 0,zero_add,av_def,av_def] at h
  apply mul_left_cancel₀ tp.ne'
  rw [←h]
  congr 1
  exact av_eq (fun t => mul_comm _ _)

theorem Lobe.midpoint (p : Lobe k a b) (u : Lifted θ k 1) (ck : Continuous k)
    (mass : J a b (dip k)=d) :
    ∃ c : ℝ, θ a-c=π*d ∧ θ b-c= -(π*d) ∧ ∀ s∈Icc a b, |θ s-c| ≤ π*d := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => u.d x) (ck.intervalIntegrable a b)
  rw [J_eq (g:=fun s => -k s) p.ab (fun t ht => dip_eq (p.neg t ht)),
    J,intervalIntegral.integral_neg,h,div_eq_iff tp.ne',tau] at mass
  let c := (θ a+θ b)/2
  have left : θ a-c=π*d := by unfold c;linarith only [mass]
  have right : θ b-c= -(π*d) := by unfold c;linarith only [mass]
  have m : AntitoneOn θ (Icc a b) := antitoneOn_of_hasDerivWithinAt_nonpos
    (convex_Icc a b) (cont u.d).continuousOn (fun t _ => (u.d t).hasDerivWithinAt)
    (fun t ht => p.neg t (interior_subset ht))
  refine ⟨c,left,right,fun t ht => abs_le.mpr ⟨?_,?_⟩⟩
  · rw [←right];exact sub_le_sub_right (m ht (right_mem_Icc.mpr p.ab) ht.2) _
  rw [←left];exact sub_le_sub_right (m (left_mem_Icc.mpr p.ab) ht ht.1) _

theorem Lobe.arc (p : Lobe k a b) (u : Lifted θ k 1) (ck : Continuous k)
    (left : θ a-c=π*d) (right : θ b-c= -(π*d)) :
    J a b (fun t => dip k t*view θ c t)=J (-(π*d)) (π*d) weight := by
  have h := intervalIntegral.integral_comp_mul_deriv (a:=a) (b:=b)
    (fun t _ => (u.d t).sub_const c) ck.continuousOn weight_c
  simp only [Function.comp_apply,left,right] at h
  rw [J_eq (g:=fun t => -(weight (θ t-c)*k t)) p.ab
    (fun t ht => by rw [dip_eq (p.neg t ht),view];ring),
    J,J,intervalIntegral.integral_neg,h,intervalIntegral.integral_symm,neg_neg]

/-- All information about the angle needed by the two tests. -/
structure Price (k w : ℝ → ℝ) (d : ℝ) : Prop where
  cw : Continuous w
  pw : Function.Periodic w tau
  sq : av (fun s => w s^2)=1
  charge : 0.9316 ≤ av (fun s => k s*w s)
  cost : 1.062*d-0.538*d^3+0.316*av (dip k) ≤ av (fun s => dip k s*w s)

theorem Lobe.price (p : Lobe k a b) (u : Lifted θ k 1)
    (ck : Continuous k) (pk : Function.Periodic k tau)
    (i : l ≤ a) (j : b ≤ l+tau) (mass : J a b (dip k)=d)
    (dn : 0 ≤ d) (cap : d ≤ 1/2) :
    ∃ w,Price k w d ∧ (d ≤ 0.416 → ∀ t∈Icc a b,1.09 ≤ w t) := by
  obtain ⟨c,h,g,m⟩ := p.midpoint u ck mass
  have cv := view_c u c
  have pv := view_p u c
  have cd := dip_c ck
  have pd := dip_p pk
  refine ⟨view θ c,⟨cv,pv,view_sq u c,(view_charge u ck c).symm ▸ mean_weight,?_⟩,?_⟩
  · let f (t : ℝ) := dip k t*view θ c t-0.316*dip k t
    have pf : Function.Periodic f tau := by intro t;unfold f;rw [pd t,pv t]
    have le := J_inside i j (show Continuous f by unfold f;fun_prop) pf (by
      intro t
      exact sub_nonneg.mpr (by rw [mul_comm 0.316];exact
        mul_le_mul_of_nonneg_left (weight_min _) (dip_nn k t)))
    unfold f at le
    rw [J_sub (by fun_prop) (by fun_prop),J_mul,p.arc u ck h g,mass,
      av_sub (by fun_prop) (by fun_prop),av_sm] at le
    linarith only [le,small_arc dn cap]
  · intro dd t ht
    have bound : π ≤ 3.1416 := by have q := tu;unfold tau at q;linarith only [q]
    have ml : |θ t-c| ≤ π/2 := (m t ht).trans
      (by linarith only [mul_le_mul_of_nonneg_left cap pi_pos.le])
    have bs := (m t ht).trans (mul_le_mul bound dd dn (by norm_num))
    have sq := pow_le_pow_left₀ (abs_nonneg _) bs 2
    rw [sq_abs] at sq
    unfold view;linarith only [sq,quadratic ml]

end ClosedSimilarity.OneTurn

#print axioms ClosedSimilarity.OneTurn.small_arc
#print axioms ClosedSimilarity.OneTurn.view_charge
#print axioms ClosedSimilarity.OneTurn.Lobe.price
