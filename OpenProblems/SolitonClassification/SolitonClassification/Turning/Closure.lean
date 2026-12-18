import SolitonClassification.Turning.Modulation

/-! # Taylor estimates for tangent closure -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open Real
open ClosedSimilarity.Paired
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Turning

theorem rises {a b : ℝ} (ab : a ≤ b) {f g : ℝ → ℝ}
    (d : ∀ t, HasDerivAt f (g t) t) (p : ∀ t ∈ Icc a b, 0 ≤ g t) : f a ≤ f b := by
  have h : MonotoneOn f (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (cont d).continuousOn
      (fun t _ => (d t).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(d t).deriv]
    exact p t (interior_subset ht)
  exact h (left_mem_Icc.mpr ab) (right_mem_Icc.mpr ab) ab

/-- An affine majorant for the second derivative, integrated with
the exact Taylor weight. The sign parameter handles both bounds. -/
theorem cos_support (x y σ a b : ℝ)
    (h : ∀ t ∈ Icc (0:ℝ) 1, σ*cos (x+t*y) ≤ a+b*t) :
    -(a/2+b/6)*y^2 ≤ σ*(cos (x+y)-cos x+sin x*y) := by
  let F (t : ℝ) := σ*(cos (x+t*y)+(t-1)*y*sin (x+t*y))+
    y^2*(a*(t-t^2/2)+b*(t^2/2-t^3/3))
  let g (t : ℝ) := y^2*(1-t)*(a+b*t-σ*cos (x+t*y))
  have d (t : ℝ) : HasDerivAt F (g t) t := by
    have i := hasDerivAt_id' t
    have r := (i.mul_const y).const_add x
    apply ((((r.cos).add (((i.sub_const 1).mul_const y).mul r.sin)).const_mul σ).add
      ((((i.sub ((i.pow 2).div_const 2)).const_mul a).add
        ((((i.pow 2).div_const 2).sub ((i.pow 3).div_const 3)).const_mul b)).const_mul (y^2))).congr_deriv
    unfold g
    norm_num
    ring
  have k := rises zero_le_one d (fun t ht => mul_nonneg
    (mul_nonneg (sq_nonneg y) (sub_nonneg.mpr ht.2)) (sub_nonneg.mpr (h t ht)))
  simp only [F,one_mul,zero_mul,add_zero] at k
  linarith only [k]

theorem cos_second (x y : ℝ) : |cos (x+y)-cos x+sin x*y| ≤ (1/2)*y^2 := by
  apply abs_le.mpr
  have l := cos_support x y 1 1 0 (fun t _ => by linarith [cos_le_one (x+t*y)])
  have r := cos_support x y (-1) 1 0 (fun t _ => by linarith [neg_one_le_cos (x+t*y)])
  constructor <;> linarith

theorem cos_third (x y : ℝ) (h : |y| ≤ 0.4) :
    -(cos x/2+0.4/6)*y^2 ≤ cos (x+y)-cos x+sin x*y := by
  have p (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 1*cos (x+t*y) ≤ cos x+0.4*t := by
    have k := (abs_le.mp (abs_cos_sub_cos_le (x+t*y) x)).2
    rw [add_sub_cancel_left,abs_mul,abs_of_nonneg ht.1] at k
    linarith only [k,mul_le_mul_of_nonneg_left h ht.1]
  simpa only [one_mul] using cos_support x y 1 (cos x) 0.4 p

end ClosedSimilarity.Turning

namespace ClosedSimilarity.Turning

/-- Closure of the unit tangent is invariant under adding a constant
angle. A zero-turn curve can therefore be studied in the zero-mean gauge. -/
structure ClosedAngle (θ k : ℝ → ℝ) : Prop where
  p : Function.Periodic θ tau
  d : ∀ t, HasDerivAt θ (k t) t
  c : Continuous k
  x : av (fun t => cos (θ t)) = 0
  y : av (fun t => sin (θ t)) = 0

structure Fixed (θ k : ℝ → ℝ) : Prop extends Axial θ k where
  sign : firstC θ ≤ 0
  close : av (fun t => cos (θ t)) = 0
  cap : rms k^2 ≤ 2.86489

theorem ClosedAngle.fixed {θ k : ℝ → ℝ} (h : ClosedAngle θ k)
    (pk : Function.Periodic k tau) (cap : tau*rms k^2 ≤ 18) :
    ∃ a : ℝ, Fixed (fun t => θ (t+a) - av θ) (fun t => k (t+a)) := by
  let f (t : ℝ) := θ t-av θ
  have c := cont h.d
  have cf : Continuous f := by unfold f; fun_prop
  have pf : Function.Periodic f tau := by
    intro t;unfold f;rw [h.p t]
  obtain ⟨a,v,w⟩ := phase pf cf
  refine ⟨a,⟨⟨?_,?_,?_,?_,v⟩,w,?_,?_⟩⟩
  · intro t;dsimp only;rw [add_right_comm,h.p (t+a)]
  · intro t
    apply (((h.d (t+a)).comp t ((hasDerivAt_id' t).add_const a)).sub_const (av θ)).congr_deriv
    ring
  · have r := h.c;fun_prop
  · rw [av_shift pf a]
    unfold f
    rw [av_sub c continuous_const,av_c,sub_self]
  · have p : Function.Periodic (fun t => cos (f t)) tau := pf.comp cos
    rw [av_shift p a]
    unfold f
    simp only [cos_sub]
    rw [av_add (by fun_prop) (by fun_prop),av_ms,av_ms,h.x,h.y]
    ring
  · have p : Function.Periodic (fun t => k t^2) tau := pk.comp (fun x => x^2)
    rw [rsq,av_shift p a,←rsq]
    exact budget cap

theorem Fixed.floor {θ k : ℝ → ℝ} (h : Fixed θ k) : 2 ≤ rms θ^2 := by
  have c := h.cf
  have p := av_le (f:=fun t => 1-(1/2)*θ t^2)
    (g:=fun t => cos (θ t)) (by fun_prop) (by fun_prop)
    (fun t => by linarith only [one_sub_sq_div_two_le_cos (x:=θ t)])
  rw [av_sub continuous_const (by fun_prop),av_c,av_sm,←rsq,h.close] at p
  linarith

end ClosedSimilarity.Turning

namespace ClosedSimilarity.Turning

variable {θ ψ : ℝ → ℝ} (c : Continuous θ) (q : Continuous ψ)
  (p : av (fun t => cos (θ t)) = 0)
  (d : |av (fun t => cos (ψ t))| ≤ 0.0001)
include c q p d

theorem close_second :
    |av (fun t => sin (ψ t)*(θ t-ψ t))| ≤ 0.0001+(1/2)*rms (fun t => θ t-ψ t)^2 := by
  let e (t : ℝ) := cos (θ t)-cos (ψ t)+sin (ψ t)*(θ t-ψ t)
  let r (t : ℝ) := (1/2)*(θ t-ψ t)^2
  have i (t : ℝ) : |e t| ≤ r t := by
    simpa only [e,r,add_sub_cancel] using cos_second (ψ t) (θ t-ψ t)
  have ce : Continuous e := by unfold e;fun_prop
  have cr : Continuous r := by unfold r;fun_prop
  have l := av_le cr.neg ce (fun t => (abs_le.mp (i t)).1)
  have u := av_le ce cr (fun t => (abs_le.mp (i t)).2)
  change av (fun t => -r t) ≤ _ at l
  rw [av_neg] at l
  unfold r e at l u
  rw [av_add (by fun_prop) (by fun_prop),av_sub (by fun_prop) (by fun_prop),p,av_sm,←rsq] at l u
  rw [abs_le] at d ⊢
  constructor <;> linarith

theorem close_third (s : ∀ t, |θ t-ψ t| ≤ 0.4) :
    -av (fun t => sin (ψ t)*(θ t-ψ t)) ≤ 0.0001+
      (1/2)*av (fun t => cos (ψ t)*(θ t-ψ t)^2)+0.4/6*rms (fun t => θ t-ψ t)^2 := by
  have i (t : ℝ) : -((1/2)*(cos (ψ t)*(θ t-ψ t)^2)+0.4/6*(θ t-ψ t)^2) ≤
      cos (θ t)-cos (ψ t)+sin (ψ t)*(θ t-ψ t) := by
    have e := cos_third (ψ t) (θ t-ψ t) (s t)
    rw [add_sub_cancel] at e
    linarith only [e]
  have j := av_le (f:=fun t => -((1/2)*(cos (ψ t)*(θ t-ψ t)^2)+0.4/6*(θ t-ψ t)^2))
    (g:=fun t => cos (θ t)-cos (ψ t)+sin (ψ t)*(θ t-ψ t))
    (by fun_prop) (by fun_prop) i
  rw [av_neg,av_add (by fun_prop) (by fun_prop),av_sm,av_sm,←rsq,
    av_add (by fun_prop) (by fun_prop),av_sub (by fun_prop) (by fun_prop),p] at j
  linarith only [j,(abs_le.mp d).1]

end ClosedSimilarity.Turning

#print axioms ClosedSimilarity.Turning.cos_support
#print axioms ClosedSimilarity.Turning.cos_second
#print axioms ClosedSimilarity.Turning.cos_third
#print axioms ClosedSimilarity.Turning.ClosedAngle.fixed
#print axioms ClosedSimilarity.Turning.Fixed.floor
#print axioms ClosedSimilarity.Turning.close_second
#print axioms ClosedSimilarity.Turning.close_third
