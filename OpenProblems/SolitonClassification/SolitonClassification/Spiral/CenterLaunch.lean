import SolitonClassification.Spiral.UniformSupport

/-! # Uniform estimates for data on the two initial slope faces -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Spiral

section
open RadialTurns
variable {a b L t r s l h d c : ℝ} {u : PeriodicSupportProfile a b L}
variable {z w : Vector4}

variable {X : Type} [TopologicalSpace X] {B C S : X → ℝ}

def seed (c : ℝ) : Vector4 := ![0,c,0,0]

def launch (b c : ℝ) : PeriodicSupportProfile 1 b 0 :=
  (PhysicalFlow.realizes 1 b (seed c)).choose

theorem initial (b c : ℝ) :
    Pin (launch b c) 0 ∧ (launch b c).v 0=c := by
  have k := (PhysicalFlow.realizes 1 b (seed c)).choose_spec
  exact ⟨⟨congrFun k 0,congrFun k 2,congrFun k 3⟩,congrFun k 1⟩

theorem initial_data (b c : ℝ) : data (launch b c) 0 = seed c := by
  obtain ⟨k,v⟩ := initial b c
  funext i
  fin_cases i <;> simp [data,seed,F,G,v,k.inflection,k.normal,k.tangent]

theorem launch_eq (b c : ℝ) :
    data (launch b c)=travel 1 b (seed c) :=
  unique (data_ode _) (initial_data _ _)

theorem straight : data (launch 0 0) = fun t => ![0,0,0,t] := by
  rw [launch_eq]
  symm
  apply unique _ rfl
  intro t
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i <;> simp [driven] <;> first | exact hasDerivAt_const _ _ | exact hasDerivAt_id' _

theorem coords (e : Continuous B) (f : Continuous C) (g : Continuous S) (i : Fin 4) :
    Continuous (fun y => data (launch (B y) (C y)) (S y) i) := by
  simp_rw [launch_eq]
  have h : Continuous (fun y => seed (C y)) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [seed] <;> fun_prop
  exact (continuous_apply i).comp (travel_c.comp
    ((continuous_const.prodMk (e.prodMk h)).prodMk g))

theorem four (e : Continuous B) (f : Continuous C) (g : Continuous S) :
    Continuous (fun y => (launch (B y) (C y)).k (S y)) ∧
    Continuous (fun y => (launch (B y) (C y)).v (S y)) ∧
    Continuous (fun y => F (launch (B y) (C y)) (S y)) ∧
    Continuous (fun y => G (launch (B y) (C y)) (S y)) := by
  refine ⟨coords e f g 0,coords e f g 1,?_,coords e f g 3⟩
  exact (coords e f g 2).neg.congr (fun _ => neg_neg _)

theorem support_c (e : Continuous B) (f : Continuous C) (g : Continuous S) :
    Continuous (fun y => (launch (B y) (C y)).p (S y)) ∧
    Continuous (fun y => (launch (B y) (C y)).q (S y)) := by
  obtain ⟨_,_,m,n⟩ := four e f g
  have p (y) : (1:ℝ)^2+B y^2 ≠ 0 := by positivity
  constructor
  · refine Continuous.congr ((((m.const_mul (-1)).sub (e.mul n))).div
      (continuous_const.add (e.pow 2)) p) (fun y => ?_)
    exact (div_eq_iff (p y)).mpr ((recover _ _).1.trans (mul_comm _ _))
  · refine Continuous.congr ((((n.const_mul 1).sub (e.mul m))).div
      (continuous_const.add (e.pow 2)) p) (fun y => ?_)
    exact (div_eq_iff (p y)).mpr ((recover _ _).2.trans (mul_comm _ _))

end

/-! ## Uniform physical estimates before departure -/

section
open RadialTurns
variable {a b L t r s l h d c : ℝ} {u : PeriodicSupportProfile a b L}
variable {z w : Vector4}

variable {T K e : ℝ}

def stage (b c s : ℝ) : Input := (1,b,data (launch b c) s)

theorem seed_dist (m : |b| ≤ e) (n : |c| ≤ e) :
    dist (stage 0 0 0) (stage b c 0) ≤ e := by
  have h : 0 ≤ e := (abs_nonneg _).trans m
  simp only [stage,initial_data,Prod.dist_eq,dist_self,Real.dist_eq,zero_sub,abs_neg]
  refine max_le h (max_le m ((dist_pi_le_iff h).mpr ?_))
  intro i
  fin_cases i <;> simp [seed,Real.dist_eq,h,n]

structure Near (x : PeriodicSupportProfile 1 b 0) (T r : ℝ) : Prop where
  k : ∀ s ∈ Icc (0:ℝ) T, |x.k s| ≤ r
  v : ∀ s ∈ Icc (0:ℝ) T, |x.v s| ≤ r
  f : ∀ s ∈ Icc (0:ℝ) T, |F x s| ≤ r
  g : ∀ s ∈ Icc (0:ℝ) T, |G x s-s| ≤ r

theorem close_stage (w : ∀ s ∈ Icc (0:ℝ) T, dist (stage 0 0 s) (stage b c s) ≤ e) :
    Near (launch b c) T e := by
  have h (s : ℝ) (i : s ∈ Icc (0:ℝ) T) (j : Fin 4) :
      dist (data (launch b c) s j) (![0,0,0,s] j) ≤ e := by
    have a := w s i
    rw [stage,stage,Prod.dist_eq,Prod.dist_eq,dist_comm (data _ _) _,straight] at a
    exact (dist_le_pi_dist _ _ _).trans (le_trans (le_max_right ..)
      (le_trans (le_max_right ..) a))
  constructor
  · intro s i; simpa [Real.dist_eq,data] using h s i 0
  · intro s i; simpa [Real.dist_eq,data] using h s i 1
  · intro s i; simpa [Real.dist_eq,data] using h s i 2
  · intro s i; simpa [Real.dist_eq,data] using h s i 3

theorem estimate (p : 0 ≤ T) :
    ∃ K : ℝ, 0<K ∧ ∀ {b c e : ℝ}, |b| ≤ e → |c| ≤ e → e*K < 1 →
      Near (launch b c) T (e*K) := by
  have w (b c : ℝ) : Solves system (stage b c) := adjoin (data_ode _)
  obtain ⟨K,h,d⟩ := (w 0 0).tube regular p
  refine ⟨K,h,fun m n s => ?_⟩
  have u := mul_le_mul_of_nonneg_right (seed_dist m n) h.le
  exact close_stage fun t i =>
    (d _ (w _ _) (u.trans_lt s) _ (by rw [abs_of_nonneg i.1]; exact i.2)).trans u

end

/-! ## Direct one-sided launch estimates from three differential inequalities -/

section
open RadialTurns
variable {a b L t r s l h d c : ℝ} {u : PeriodicSupportProfile a b L}

variable {T A K ε m σ τ : ℝ} {x : PeriodicSupportProfile 1 b 0}

structure Side (x : PeriodicSupportProfile 1 b 0) (T A m σ : ℝ) : Prop extends Near x T m where
  pin : Pin x 0
  positive : 0<A
  S : 1≤T
  sign : |σ|=1
  start : σ*x.v 0=A
  small : m≤1/2
  cubic : m^3*T ≤ A/4
  pitch : |b| *T^2 ≤ A/4

namespace Side
variable (p : Side x T A m σ)
include p

theorem along (i : s ∈ Icc (0:ℝ) T) : s/2 ≤ G x s := by
  have w := Ray.rises (f:=fun t => G x t - t/2) i.1 (by
    intro t j
    have u : t∈Icc (0:ℝ) T := ⟨j.1,j.2.trans i.2⟩
    have k := mul_le_mul ((p.k t u).trans p.small) ((p.f t u).trans p.small)
      (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at k
    exact ⟨_,(dG x t).sub ((hasDerivAt_id' t).div_const 2),
      by linarith only [(le_abs_self _).trans k]⟩)
  have g : G x 0=0 := by simp [G,p.pin.normal,p.pin.tangent]
  rw [g] at w
  linarith only [w]

theorem rising_k (j : 0≤s) (w : ∀ r ∈ Icc (0:ℝ) s, 0 ≤ σ*x.v r) : 0≤σ*x.k s := by
  have c := Ray.rises (f:=fun r => σ*x.k r) j
    (fun r i => ⟨_,(x.dk r).const_mul σ,w r i⟩)
  rwa [p.pin.inflection,mul_zero] at c

theorem force (i : s ∈ Icc (0:ℝ) T) (w : ∀ r ∈ Icc (0:ℝ) s, 0≤σ*x.v r) :
    -(|b| *T) ≤ σ*F x s := by
  have c := Ray.rises (f:=fun r => σ*F x r + |b| *r) i.1 (by
    intro r j
    have z := p.rising_k j.1 (fun t k => w _ ⟨k.1,k.2.trans j.2⟩)
    have g := p.along (s:=r) ⟨j.1,j.2.trans i.2⟩
    have k : σ*b ≤ |b| := by
      simpa only [abs_mul,p.sign,one_mul] using le_abs_self (σ*b)
    refine ⟨_,((dF x r).const_mul σ).add (hasDerivAt_const_mul (x:=r) |b|),?_⟩
    linarith only [mul_nonneg z (by linarith only [g,j.1] : 0≤G x r),k])
  have g : F x 0=0 := by simp [F,p.pin.normal,p.pin.tangent]
  rw [g] at c
  linarith only [c,mul_le_mul_of_nonneg_left i.2 (abs_nonneg b)]

theorem velocity (i : s ∈ Icc (0:ℝ) T) : A/2 < σ*x.v s := by
  let f := fun r => -(σ*x.v r)
  have e : Continuous f := continuous_iff_continuousAt.mpr fun r =>
    ((x.dv r).continuousAt.const_mul σ).neg
  apply neg_lt_neg_iff.mp
  apply Ray.fence (a:=0) (b:=T) (f:=f) e.continuousOn _ _ _ i
  · unfold f; linarith only [p.start,p.positive]
  intro t j w
  have n (r : ℝ) (k : r∈Icc 0 t) : 0 ≤ σ*x.v r := by
    have g := w _ k
    unfold f at g
    linarith only [g,p.positive]
  let y := |b| *T+m^3/2
  have v := Ray.rises (f:=fun r => σ*x.v r + y*r) j.1 (by
    intro r k
    have z : r∈Icc (0:ℝ) T := ⟨k.1,k.2.trans j.2⟩
    have d := p.force z (fun u i => n _ ⟨i.1,i.2.trans k.2⟩)
    have u : σ*x.k r^3 ≤ m^3 := by
      apply (le_abs_self _).trans
      rw [abs_mul,p.sign,one_mul,abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (p.k _ z) 3
    refine ⟨_,((bend x r).const_mul σ).add (hasDerivAt_const_mul (x:=r) y),?_⟩
    unfold y
    linarith only [u,d])
  have m₀ : 0≤m := (abs_nonneg _).trans (p.k _ j)
  have y₀ : 0≤y := by
    unfold y
    have : 0≤T := by linarith only [p.S]
    positivity
  have h := mul_le_mul_of_nonneg_left j.2 y₀
  unfold y at h v
  unfold f
  linarith only [h,v,p.start,p.positive,p.cubic,p.pitch]

theorem launch (i : s∈Icc (0:ℝ) T) :
    0 ≤ σ*x.k s ∧ A/2 ≤ σ*x.v s ∧ -(|b| *T) ≤ σ*F x s := by
  have w : ∀ r ∈ Icc (0:ℝ) s, 0 ≤ σ*x.v r := fun _ j =>
    (_root_.half_pos p.positive).le.trans (p.velocity ⟨j.1,j.2.trans i.2⟩).le
  exact ⟨p.rising_k i.1 w,(p.velocity i).le,p.force i w⟩

end Side

end

end Spiral

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Spiral.launch_eq
#print axioms ClosedSimilarity.Limits.Spiral.straight
#print axioms ClosedSimilarity.Limits.Spiral.four
#print axioms ClosedSimilarity.Limits.Spiral.support_c
#print axioms ClosedSimilarity.Limits.Spiral.estimate
#print axioms ClosedSimilarity.Limits.Spiral.Side.launch
#print axioms ClosedSimilarity.Limits.Spiral.Side.velocity
