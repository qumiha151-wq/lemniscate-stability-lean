import Migration.Focus.Extremal

/-! An extremizer by uniform convergence, without a spectral theorem. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Focus
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

section

open Real

theorem uniform_real_limit (g : ℕ → ℝ → ℝ)
    (h : ∀ ε : ℝ, 0<ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ x, dist (g m x) (g n x) < ε) :
    ∃ u, TendstoUniformly g u atTop := by
  have j (x : ℝ) : ∃ v, Tendsto (fun n => g n x) atTop (𝓝 v) := by
    apply cauchySeq_tendsto_of_complete
    apply Metric.cauchySeq_iff.mpr
    intro ε e
    obtain ⟨N,k⟩ := h ε e
    exact ⟨N,fun m a n b => k m a n b x⟩
  choose u t using j
  refine ⟨u,Metric.tendstoUniformly_iff.mpr ?_⟩
  intro ε e
  obtain ⟨N,k⟩ := h (ε/2) (by linarith)
  apply eventually_atTop.mpr
  refine ⟨N,fun n b x => ?_⟩
  have z : dist (u x) (g n x) ≤ ε/2 :=
    le_of_tendsto ((t x).dist tendsto_const_nhds)
      (eventually_atTop.mpr ⟨N,fun m a => (k m a n b x).le⟩)
  linarith

theorem uniform_mass {g : ℕ → ℝ → ℝ} {u : ℝ → ℝ}
    (c : ∀ n, Continuous (g n)) (t : TendstoUniformly g u atTop) :
    Tendsto (fun n => mass (fun x => u x-g n x)) atTop (𝓝 0) := by
  have a := t.continuous (Eventually.frequently (Eventually.of_forall c))
  apply Metric.tendsto_nhds.mpr
  intro ε e
  filter_upwards [Metric.tendstoUniformly_iff.mp t (√(ε/2)) (sqrt_pos.2 (by linarith))] with n h
  have v : mass (fun x => u x-g n x) ≤ ε/2 := by
    apply mass_dom (a.sub (c n))
    intro x _
    have k := pow_le_pow_left₀ (dist_nonneg) (h x).le 2
    rw [Real.dist_eq,sq_abs,sq_sqrt (by linarith)] at k
    exact k
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (mass_nn _)]
  linarith

namespace Frame
variable (F : Frame)
structure Sequence (f : ℕ → ℝ → ℝ) : Prop where
  c : ∀ n, Continuous (f n)
  p : ∀ n, Function.Periodic (f n) T
  normed : ∀ n, prod F.X (f n)=1
  loss : Tendsto (fun n => F.loss (f n)) atTop (𝓝 0)

theorem sequence (t : 1/2<F.top) (h : 1/2 ≤ mass F.X) : ∃ f, F.Sequence f := by
  have j (n : ℕ) := F.near t h (show 0<(1:ℝ)/(n+1) by positivity)
  choose f a b c d using j
  refine ⟨f,a,b,c,?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun n => F.loss_nn (a n) (b n))
    (fun n => (d n).le)

variable {F} {f : ℕ → ℝ → ℝ}
theorem Sequence.uniform (s : F.Sequence f) (t : 1/2<F.top) (h : 1/2 ≤ mass F.X) :
    ∃ u, TendstoUniformly (fun n => F.H (f n)) u atTop := by
  apply uniform_real_limit
  intro ε e
  have z : 0 < F.top-1/2 := by linarith
  have b := s.loss.eventually (gt_mem_nhds (show 0 < (F.top-1/2)*ε^2/16 by positivity))
  obtain ⟨N,k⟩ := eventually_atTop.mp b
  refine ⟨N,fun m a n l x => ?_⟩
  have r := F.near_dist h (s.c m) (s.c n) (s.p m) (s.p n) (s.normed m) (s.normed n)
  have i := mul_le_mul_of_nonneg_left (F.diff_cap (s.c m) (s.c n) (s.p m) (s.p n) x) z.le
  have u : (F.H (f m) x-F.H (f n) x)^2 < ε^2 := by
    apply lt_of_mul_lt_mul_left _ z.le
    linarith [k m a,k n l]
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by nlinarith,by nlinarith⟩
end Frame

end

section

open Real

theorem mass_triangle {u v w : ℝ → ℝ}
    (a : Continuous u) (b : Continuous v) (c : Continuous w) :
    mass (fun t => u t-w t) ≤
      2*(mass (fun t => u t-v t)+mass (fun t => v t-w t)) := by
  have i : Continuous (fun t => u t-v t) := a.sub b
  have j : Continuous (fun t => v t-w t) := b.sub c
  have p : (fun t => u t-w t)=(fun t => (u t-v t)+(v t-w t)) := by funext t;ring
  rw [p,mass_add i j]
  linarith [prod_range i j]

namespace Frame
variable {F : Frame} {f : ℕ → ℝ → ℝ} {u : ℝ → ℝ}
namespace Sequence
variable (s : F.Sequence f)
include s

theorem residual_limit (t : 1/2<F.top) (a : Continuous u)
    (l : TendstoUniformly (fun n => F.H (f n)) u atTop) :
    Tendsto (fun n => mass (fun x => u x-F.top*f n x)) atTop (𝓝 0) := by
  have j := uniform_mass (fun n => F.cont (s.c n)) l
  have k := (j.add (s.loss.const_mul 2)).const_mul 2
  simp only [mul_zero,add_zero] at k
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds k
    (fun _ => mass_nn _) ?_
  intro n
  have c : Continuous (fun x => F.top*f n x) := continuous_const.mul (s.c n)
  exact (mass_triangle a (F.cont (s.c n)) c).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (F.small_residual t (s.c n) (s.p n))) two_pos.le)

theorem limit_pair (t : 1/2<F.top)
    (l : TendstoUniformly (fun n => F.H (f n)) u atTop) :
    Continuous u ∧ Function.Periodic u T ∧ prod F.X u=F.top ∧
    F.H u=fun x => F.top*u x := by
  have a : Continuous u := l.continuous
    (Eventually.frequently (Eventually.of_forall fun n => F.cont (s.c n)))
  have p : Function.Periodic u T := by
    intro x
    apply tendsto_nhds_unique (l.tendsto_at (x+T))
    simp only [F.full (s.c _) (s.p _) x]
    exact l.tendsto_at x
  have v := s.residual_limit t a l
  refine ⟨a,p,?_,?_⟩
  · have i := v.const_mul (mass F.X)
    rw [mul_zero] at i
    have k : (prod F.X u-F.top)^2 ≤ 0 := by
      apply le_of_tendsto_of_tendsto tendsto_const_nhds i
      apply Eventually.of_forall;intro n
      have c : Continuous (fun x => F.top*f n x) := continuous_const.mul (s.c n)
      have h := cs (f:=fun x => u x-F.top*f n x) (a.sub c) F.cx
      rw [prod_sub a c F.cx,prod_comm u,prod_scale,prod_comm (f n) F.X,s.normed n,
        mul_one,mul_comm _ (mass F.X)] at h
      exact h
    nlinarith
  · funext x
    have i := v.const_mul 4
    rw [mul_zero] at i
    have j := ((tendsto_const_nhds (x:=F.H u x)).sub ((l.tendsto_at x).const_mul F.top)).pow 2
    have k : (F.H u x-F.top*u x)^2 ≤ 0 := by
      apply le_of_tendsto_of_tendsto j i
      apply Eventually.of_forall;intro n
      have c : Continuous (fun x => F.top*f n x) := continuous_const.mul (s.c n)
      have h := F.diff_cap a c p (fun t => by simp only [s.p n t]) x
      rw [F.scale] at h
      exact h
    nlinarith
end Sequence

theorem attain (F : Frame) (t : 1/2<F.top) (h : 1/2 ≤ mass F.X) :
    ∃ u : ℝ → ℝ, Continuous u ∧ Function.Periodic u T ∧ prod F.X u=F.top ∧
       F.H u=fun x => F.top*u x := by
  obtain ⟨f,s⟩ := F.sequence t h
  obtain ⟨u,r⟩ := s.uniform t h
  exact ⟨u,s.limit_pair t r⟩
end Frame

end

section

open Real

theorem prod_scale_right (c : ℝ) (f g : ℝ → ℝ) :
    prod f (fun t => c*g t)=c*prod f g := by
  rw [prod_comm,prod_scale,prod_comm]
theorem prod_add_right {f g : ℝ → ℝ} (a : Continuous f) (b : Continuous g)
    {k : ℝ → ℝ} (c : Continuous k) :
    prod k (fun x => f x+g x)=prod k f+prod k g := by
  rw [prod_comm,prod_add a b c,prod_comm f,prod_comm g]

namespace Frame
variable (F : Frame) {f u : ℝ → ℝ}

theorem top_anti (t : 1/2<F.top) (a : Continuous f) (p : Function.Periodic f T)
    (e : F.H f=fun x => F.top*f x) : Function.Antiperiodic f π := by
  obtain ⟨u,v,c,d,h,k,rfl⟩ := split_parity a p
  have j := congrArg (prod u) e
  rw [F.add c d,prod_add_right (F.cont c) (F.cont d) c,mixed h (F.anti k),add_zero,
    prod_scale_right,prod_add_right c d c,prod_self,mixed h k,add_zero] at j
  have z : mass u ≤ 0 := by
    by_contra! m
    linarith [(F.per_quad c h).2,mul_lt_mul_of_pos_right t m]
  have r := mass_zero c (half_period h) z
  intro x; simp only [r,k x,zero_add]

theorem top_eigen (t : 1/2<F.top) (h : 1/2 ≤ mass F.X) :
    ∃ u : ℝ → ℝ, Continuous u ∧ Function.Antiperiodic u π ∧ prod F.X u=F.top ∧
      0<mass u ∧ F.H u=fun x => F.top*u x := by
  obtain ⟨u,a,p,i,j⟩ := F.attain t h
  refine ⟨u,a,F.top_anti t a p j,i,?_,j⟩
  have l := cs F.cx a
  rw [i] at l
  exact pos_of_mul_pos_right ((sq_pos_of_pos (by linarith : 0<F.top)).trans_le l) (mass_nn _)

/-- A rank-one argument. Only the two indicated inner products are needed,
so it also applies after compression onto a constrained subspace. -/
theorem rigidity (t : 1/2<F.top) (h : 1/2 ≤ mass F.X)
    (a : Continuous u) (p : Function.Periodic u T) (i : prod F.X u=F.top)
    (e : F.H u=fun x => F.top*u x)
    (c : Continuous f) (q : Function.Periodic f T) (m : 0<mass f)
    {r : ℝ} (k : 1/2<r) (b : prod f (F.H f)=r*mass f)
    (z : prod u (F.H f)=r*prod u f) : r=F.top ∧ ∃ d : ℝ, f=fun x => d*u x := by
  have rt : r ≤ F.top := F.le_top c q m b.ge
  let l := -prod F.X f/F.top
  let w := fun x => l*u x+f x
  have cl : Continuous (fun t => l*u t) := continuous_const.mul a
  have cw : Continuous w := cl.add c
  have pw : Function.Periodic w T := per_comb p q _
  have tz : F.top ≠ 0 := by linarith
  have zw : prod F.X w=0 := by
    unfold w
    rw [prod_add_right cl c F.cx,prod_scale_right,i]
    unfold l;field_simp;ring
  have ju : prod u (F.H u)=F.top*mass u := by rw [e,prod_scale_right,prod_self]
  have jf : prod f (F.H u)=r*prod u f := by rw [F.symmetry c a q p,z]
  have gr : r*mass w ≤ prod w (F.H w) := by
    unfold w
    rw [mass_comb a c,F.quad_comb a c p q,ju,b,jf]
    linarith [mul_le_mul_of_nonneg_right rt (mul_nonneg (sq_nonneg l) (mass_nn u))]
  have mw : mass w ≤ 0 := by
    by_contra! n
    linarith [F.global_perp cw pw h zw,mul_lt_mul_of_pos_right k n]
  have eq : f=fun x => -l*u x := by
    funext x
    have r := mass_zero cw pw mw x
    unfold w at r
    linarith
  refine ⟨?_, -l,eq⟩
  have j : F.H f=fun x => F.top*f x := by
    rw [eq,F.scale,e]
    funext x;ring
  rw [j,prod_scale_right,prod_self] at b
  exact mul_right_cancel₀ m.ne' b.symm
end Frame

end

end MigrationGeometry.Focus
