import Migration.Focus.Parity

/-! One-dimensional separation at the spectral edge. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Focus
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

section

open Real

theorem weight_cap {t : ℝ} (h : t ∈ Icc (0:ℝ) T) : weight t ≤ 4 := by
  have a : |π-t| ≤ π := abs_le.mpr ⟨by unfold T at h;linarith [h.2],by linarith [h.1]⟩
  have b := mul_le_mul a (abs_sin_le_one t) (abs_nonneg _) pi_pos.le
  rw [← abs_mul,mul_one] at b
  exact (le_abs_self _).trans (b.trans (by linarith [pi_lt_d2]))

theorem weight_mass : mass weight ≤ 4 := by
  have a : Continuous (fun t => weight t^2) := contW.pow 2
  have b : Continuous (fun t => 4*weight t) := continuous_const.mul contW
  have k := mean_le a b (by
    intro t h
    rw [sq];exact mul_le_mul_of_nonneg_right (weight_cap h) (weight_nonneg h))
  rw [mean_scale,mean_weight,mul_one] at k
  exact k

theorem roll_cap {f : ℝ → ℝ} (c : Continuous f) (p : Function.Periodic f T) (x : ℝ) :
    roll f x^2 ≤ 4*mass f := by
  have b : Continuous (fun t => f (x+t)) := by fun_prop
  have q : Function.Periodic (fun t => f t^2) T := fun t => by simp only [p t]
  have z : mass (fun t => f (x+t))=mass f := mean_translate q x
  have h := cs contW b
  rw [z] at h
  exact h.trans (mul_le_mul_of_nonneg_right weight_mass (mass_nn f))

theorem mass_zero {f : ℝ → ℝ} (c : Continuous f) (p : Function.Periodic f T)
    (z : mass f ≤ 0) (x : ℝ) : f x=0 := by
  by_contra a
  exact (mean_sq_pos c p a).not_ge z

namespace Frame
variable (F : Frame) {f g : ℝ → ℝ}

theorem cap (c : Continuous f) (p : Function.Periodic f T) (x : ℝ) :
    F.H f x^2 ≤ 4*mass f := by
  let u := fun t => F.X t*f t
  let v := fun t => F.Y t*f t
  have h := roll_cap (f:=u) (F.cx.mul c) (fun t => by simp [u,p t,anti_period F.px t]) x
  have k := roll_cap (f:=v) (F.cy.mul c) (fun t => by simp [v,p t,anti_period F.py t]) x
  have e : mass u+mass v=mass f := F.split_mass c
  change (F.X x*roll u x+F.Y x*roll v x)^2 ≤ _
  have a : (F.X x*roll u x+F.Y x*roll v x)^2+(F.X x*roll v x-F.Y x*roll u x)^2 =
      roll u x^2+roll v x^2 := by
    linear_combination (roll u x^2+roll v x^2) * F.unit x
  linarith [sq_nonneg (F.X x*roll v x-F.Y x*roll u x)]

theorem sub (a : Continuous f) (b : Continuous g) :
    F.H (fun x => f x-g x)=fun x => F.H f x-F.H g x := by
  rw [show (fun x => f x-g x)=(fun x => (-1)*g x+f x) by funext t;ring,F.comb b a]
  funext t;ring

theorem diff_cap (a : Continuous f) (b : Continuous g)
    (p : Function.Periodic f T) (q : Function.Periodic g T) (x : ℝ) :
    (F.H f x-F.H g x)^2 ≤ 4*mass (fun t => f t-g t) := by
  rw [←show F.H (fun t => f t-g t) x=F.H f x-F.H g x by rw [F.sub a b]]
  exact F.cap (f:=fun x => f x-g x) (a.sub b) (fun t => by simp only [p t,q t]) x

theorem rank_one (a : Continuous f) (p : Function.Periodic f T) (h : 1/2 ≤ mass F.X) :
    prod f (F.H f) ≤ mass f/2+prod F.X f^2 := by
  obtain ⟨u,v,b,c,q,r,rfl⟩ := split_parity a p
  rw [F.split_parity_prod b c q r,split_mass_parity b c q r,
    prod_comm F.X,prod_add b c F.cx,mixed q F.px,zero_add,prod_comm v F.X]
  have s := mul_le_mul_of_nonneg_right (show mass F.Y ≤ 1/2 by linarith [F.total]) (mass_nn v)
  linarith [(F.per_quad b q).2,(F.anti_quad c r).2,cs F.cy c]
end Frame

end

section

open Real
namespace Frame
variable (F : Frame) {f : ℝ → ℝ}

def levels : Set ℝ := { k | ∃ f : ℝ → ℝ, Continuous f ∧ Function.Periodic f T ∧
  0<mass f ∧ k*mass f ≤ prod f (F.H f) }

def top := sSup F.levels

theorem levels_ne : F.levels.Nonempty := by
  refine ⟨prod (fun _ => 1) (F.H fun _ => 1),fun _ => 1,continuous_const,fun _ => rfl,?_,?_⟩
  · rw [mass_const]; norm_num
  · rw [mass_const,one_pow,mul_one]
theorem levels_le : F.μ ∈ upperBounds F.levels := by
  rintro k ⟨f,a,p,m,t⟩
  exact le_of_mul_le_mul_right (t.trans (F.global_quad a p).2) m

theorem top_le : F.top ≤ F.μ := csSup_le F.levels_ne F.levels_le
theorem top_one : F.top ≤ 1 := F.top_le.trans F.μ_one
theorem le_top (a : Continuous f) (p : Function.Periodic f T)
    (m : 0<mass f) {k : ℝ} (h : k*mass f ≤ prod f (F.H f)) : k ≤ F.top :=
  le_csSup ⟨_,F.levels_le⟩ (show k ∈ F.levels from ⟨f,a,p,m,h⟩)

theorem upper (a : Continuous f) (p : Function.Periodic f T) :
    prod f (F.H f) ≤ F.top*mass f := by
  rcases (mass_nn f).eq_or_lt with m|m
  · have e := cs a (F.cont a)
    rw [←m,zero_mul] at e
    rw [←m,mul_zero]
    nlinarith
  exact (div_le_iff₀ m).mp (F.le_top a p m (le_of_eq (div_mul_cancel₀ _ m.ne')))

def loss (f : ℝ → ℝ) := F.top*mass f-prod f (F.H f)
theorem loss_nn (a : Continuous f) (p : Function.Periodic f T) : 0≤F.loss f :=
  sub_nonneg.mpr (F.upper a p)

theorem loss_scale (b : ℝ) (f : ℝ → ℝ) :
    F.loss (fun t => b*f t)=b^2*F.loss f := by
  rw [loss,F.scale,mass_scale,prod_scale,prod_comm,prod_scale,prod_comm,loss]
  ring

theorem top_norm (t : 1/2 < F.top) (a : Continuous f) (p : Function.Periodic f T) :
    mass (F.H f) ≤ F.top^2*mass f := by
  apply F.polarization (by linarith : 0<F.top) a p (fun _ c q => F.upper c q)
  intro g c q
  linarith [(F.global_quad c q).1,mul_le_mul_of_nonneg_right t.le (mass_nn g)]

theorem small_residual (t : 1/2 < F.top) (a : Continuous f) (p : Function.Periodic f T) :
    mass (fun x => F.H f x-F.top*f x) ≤ 2*F.loss f := by
  have h : Continuous (fun x => F.top*f x) := continuous_const.mul a
  rw [mass_sub (F.cont a) h,mass_scale,prod_comm,prod_scale]
  have i := mul_le_mul_of_nonneg_right F.top_one (F.loss_nn a p)
  unfold loss at i ⊢
  linarith [F.top_norm t a p]
end Frame

end

section

open Real
namespace Frame
variable (F : Frame) {f g : ℝ → ℝ}

theorem near (t : 1/2 < F.top) (h : 1/2 ≤ mass F.X) {ε : ℝ} (e : 0<ε) :
    ∃ f : ℝ → ℝ, Continuous f ∧ Function.Periodic f T ∧ prod F.X f=1 ∧ F.loss f < ε := by
  let u := (F.top-1/2)/2
  have v : 0<u := by unfold u;linarith
  have j : F.top-min u (ε*u) < F.top := sub_lt_self _ (lt_min v (mul_pos e v))
  obtain ⟨k,⟨g,c,p,m,b⟩,l⟩ := exists_lt_of_lt_csSup F.levels_ne j
  have r : u*mass g ≤ (prod F.X g)^2 := by
    have i : 1/2+u ≤ k := by
      have q := min_le_left u (ε*u)
      unfold u at q l ⊢
      linarith
    linarith [mul_le_mul_of_nonneg_right i m.le,F.rank_one c p h]
  have z : prod F.X g ≠ 0 := by
    intro sg
    rw [sg,zero_pow (by decide : 2 ≠ 0)] at r
    exact (mul_pos v m).not_ge r
  have w : F.loss g < ε*(prod F.X g)^2 := by
    have i : F.top-k < ε*u := by linarith [min_le_right u (ε*u)]
    unfold loss
    linarith [mul_lt_mul_of_pos_right i m,mul_le_mul_of_nonneg_left r e.le]
  refine ⟨fun t => (prod F.X g)⁻¹*g t,continuous_const.mul c,
    fun x => by simp only [p x],?_,?_⟩
  · rw [prod_comm,prod_scale,prod_comm g F.X,inv_mul_cancel₀ z]
  · rw [F.loss_scale,inv_pow,inv_mul_lt_iff₀ (sq_pos_of_ne_zero z),mul_comm]
    exact w

theorem loss_pair (a : Continuous f) (b : Continuous g)
    (p : Function.Periodic f T) (q : Function.Periodic g T) :
    F.loss (fun t => f t-g t) ≤ 2*(F.loss f+F.loss g) := by
  have v := F.loss_nn (f:=fun t => f t+g t) (a.add b) (fun t => by simp only [p t,q t])
  have e : (fun t => f t-g t)=(fun t => (-1)*g t+f t) := by funext t;ring
  have i : (fun t => f t+g t)=(fun t => 1*g t+f t) := by funext t;ring
  rw [i,loss,mass_comb b a,F.quad_comb b a q p] at v
  rw [e,loss,mass_comb b a,F.quad_comb b a q p,loss,loss]
  linarith

theorem near_dist (h : 1/2 ≤ mass F.X) (a : Continuous f) (b : Continuous g)
    (p : Function.Periodic f T) (q : Function.Periodic g T)
    (i : prod F.X f=1) (j : prod F.X g=1) :
    (F.top-1/2)*mass (fun t => f t-g t) ≤ 2*(F.loss f+F.loss g) := by
  have k : prod F.X (fun t => f t-g t)=0 := by
    rw [prod_comm,prod_sub a b F.cx,prod_comm f,prod_comm g,i,j,sub_self]
  have s := F.global_perp (f:=fun t => f t-g t) (a.sub b)
    (fun t => by simp only [p t,q t]) h k
  refine le_trans ?_ (F.loss_pair a b p q)
  rw [loss];linarith
end Frame

end

end MigrationGeometry.Focus
