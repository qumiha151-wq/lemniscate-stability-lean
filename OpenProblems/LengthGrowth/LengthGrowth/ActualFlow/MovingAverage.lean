import LengthGrowth.ActualFlow.NashSharp

/-! Time estimates for a shrinking observation interval. The moving average
may have a singular derivative as its spatial radius decreases. -/
noncomputable section
open Set
namespace LengthGrowth.PhaseLimit

/-- A forward differential bound and the scalar energy law control the
last dissipation value by the energy loss on a short interval. -/
theorem endpoint_dissipation (M d : ℝ → ℝ) {a b C ε : ℝ}
    (ab : a ≤ b) (cp : 0 < C) (width : C*(b-a) = ε^2)
    (md : ∀ x ∈ Icc a b, HasDerivAt M (-d x) x)
    (dd : ∀ x ∈ Icc a b, DifferentiableAt ℝ d x)
    (sg : ∀ x ∈ Icc a b, 0 ≤ d x)
    (growth : ∀ x ∈ Icc a b, ε^2 * deriv d x ≤ C*d x) :
    ε^2 * d b ≤ 2*C*(M a-M b) := by
  let f (x : ℝ) := (x-a)*d x + 2*M x
  have df (x : ℝ) (hx : x ∈ Icc a b) :
      HasDerivAt f (1*d x+(x-a)*deriv d x+2*(-d x)) x :=
    (((hasDerivAt_id' x).sub_const a).mul (dd x hx).hasDerivAt).add
      ((md x hx).const_mul 2)
  have mon : AntitoneOn f (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun x hx => (df x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (df x (interior_subset hx)).differentiableAt.differentiableWithinAt
    intro x hi
    have hx : x ∈ Icc a b := interior_subset hi
    rw [(df x hx).deriv]
    have sub : (x-a)*deriv d x ≤ d x := by
      rcases le_total (deriv d x) 0 with h|h
      · exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx.1) h).trans (sg _ hx)
      apply le_of_mul_le_mul_left _ cp
      rw [←mul_assoc]
      refine (mul_le_mul_of_nonneg_right ?_ h).trans (growth x hx)
      rw [←width]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2 _) cp.le
    linarith only [sub]
  have h := mon (left_mem_Icc.mpr ab) (right_mem_Icc.mpr ab) ab
  dsimp only [f] at h
  rw [←width]
  linarith only [mul_le_mul_of_nonneg_left h cp.le]

private theorem two_time_bound (f p : ℝ → ℝ) {s t : ℝ} (st : s ≤ t)
    (df : ∀ x ∈ Icc s t, DifferentiableAt ℝ f x)
    (dp : ∀ x ∈ Icc s t, DifferentiableAt ℝ p x)
    (bd : ∀ x ∈ Icc s t, |deriv f x| ≤ -deriv p x) :
    |f t-f s| ≤ p s-p t := by
  have dec (g : ℝ → ℝ) (dg : ∀ x ∈ Icc s t, DifferentiableAt ℝ g x)
      (ng : ∀ x ∈ Icc s t, deriv g x ≤ 0) : g t ≤ g s := by
    have h : AntitoneOn g (Icc s t) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      · exact fun x hx => (dg x hx).continuousAt.continuousWithinAt
      · exact fun x hx => (dg x (interior_subset hx)).differentiableWithinAt
      exact fun x hx => ng x (interior_subset hx)
    exact h (left_mem_Icc.mpr st) (right_mem_Icc.mpr st) st
  apply abs_le.mpr
  constructor
  · have l := dec (fun x => p x - f x) (fun x hx => (dp x hx).sub (df x hx))
      (fun x hx => by
        change deriv (p - f) x ≤ 0
        rw [((dp x hx).hasDerivAt.sub (df x hx).hasDerivAt).deriv]
        linarith only [(abs_le.mp (bd x hx)).1])
    linarith only [l]
  · have u := dec (fun x => p x + f x) (fun x hx => (dp x hx).add (df x hx))
      (fun x hx => by
        change deriv (p + f) x ≤ 0
        rw [((dp x hx).hasDerivAt.add (df x hx).hasDerivAt).deriv]
        linarith only [(abs_le.mp (bd x hx)).2])
    linarith only [u]

/-- For radius squared B²ε² + (x-s), the integrated singular error
is at most 1/B², independently of ε. -/
theorem moving_radius_bound (J M d : ℝ → ℝ) {s t B ε C : ℝ}
    (st : s ≤ t) (bp : 0 < B) (ep : 0 < ε) (cp : 0 ≤ C)
    (md : ∀ x ∈ Icc s t, HasDerivAt M (-d x) x)
    (jd : ∀ x ∈ Icc s t, DifferentiableAt ℝ J x)
    (estimate : ∀ x ∈ Icc s t,
      |deriv J x| ≤ C*(d x + ε^2/(B^2*ε^2+(x-s))^2)) :
    |J t-J s| ≤ C*(M s-M t+1/B^2) := by
  let q (x : ℝ) := B^2*ε^2+(x-s)
  have qp (x : ℝ) (hx : x ∈ Icc s t) : 0 < q x :=
    add_pos_of_pos_of_nonneg (by positivity) (sub_nonneg.mpr hx.1)
  let p (x : ℝ) := C*(M x+ε^2/q x)
  have hd (x : ℝ) (hx : x ∈ Icc s t) :
      HasDerivAt p (-(C*(d x+ε^2/q x^2))) x := by
    have dq : HasDerivAt q 1 x :=
      ((hasDerivAt_id' x).sub_const s).const_add (B^2*ε^2)
    apply (((md x hx).add ((hasDerivAt_const x (ε^2)).div dq (qp _ hx).ne')).const_mul C).congr_deriv
    ring
  have h := two_time_bound J p st jd (fun x hx => (hd x hx).differentiableAt)
    (fun x hx => by rw [(hd x hx).deriv,neg_neg]; exact estimate x hx)
  have first : ε^2/q s = 1/B^2 := by
    simp only [q,sub_self,add_zero]
    field_simp
  have last := mul_nonneg cp (div_nonneg (sq_nonneg ε) (qp t (right_mem_Icc.mpr st)).le)
  apply h.trans
  unfold p
  rw [first]
  linarith only [last]

end LengthGrowth.PhaseLimit
#print axioms LengthGrowth.PhaseLimit.moving_radius_bound
