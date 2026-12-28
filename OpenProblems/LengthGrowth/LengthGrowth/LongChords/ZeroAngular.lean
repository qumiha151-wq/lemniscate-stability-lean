import LengthGrowth.LongChords.ZeroCubic

/-! # Weak angular cancellation including the singular fibre -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

namespace LengthGrowth.LongChords.Recovery.Material.Zero

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T D r z : ℝ} {p : Flow T K M}

open Complex (I)
namespace Angular
open Oscillation.Rotor.Moments Testing Label.ForceTest
variable {p₀ : Flow T K M} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
  {Y₁ Y₂ : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {u₁ : Cohort ps c}
  {B : ℝ} {A D₀ : Mark → ℝ} {φ ψ : ℝ → ℝ}

theorem contains (i : t∈Icc 0 T) (x) :
    mark p₀ t x∈ForceTest.box 0 M := by
  have b := p₀.bd
  have e : 1+M≤Geometry.bound 0 M := by
    refine le_trans (b:=allowance M) ?_ (le_max_left _ _)
    unfold allowance;nlinarith
  have j : M≤Geometry.bound 0 M := (le_add_of_nonneg_left zero_le_one).trans e
  have h := upper_stress p₀ i x
  have k := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rw [Real.sq_sqrt (by positivity)] at k
  refine ⟨?_,?_,tangent_unit (curveAt p₀ t).regular _,norm_nonneg _,?_⟩
  · apply le_trans _ e
    have y : bend (dataAt p₀ t).u x≤M :=
      le_of_sq_le_sq (le_trans (le_add_of_nonneg_right (sq_nonneg _)) k) b.le
    change |(dataAt p₀ t).u x|≤1+M
    unfold bend at y
    nlinarith only [y,sq_abs ((dataAt p₀ t).u x),sq_nonneg (|(dataAt p₀ t).u x|-1)]
  · apply le_trans _ j
    apply le_of_sq_le_sq _ b.le
    rw [sq_abs]
    exact le_trans (le_add_of_nonneg_left (sq_nonneg _)) k
  rw [dataAt,Geometry.radius] at h
  rw [physical,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    one_div,inv_mul_eq_div]
  exact h

def test (u₁ : Cohort ps c) (A : Mark → ℝ) (φ : ℝ → ℝ) (n : ℕ) (s : ℝ) :=
  value (ps n) s (fun x =>
    A (mark (ps n) ((ps n).phys s) x)*φ ((path (u₁.smooth n)).forward ((ps n).phys s) x))

def Vanish (u₁ : Cohort ps c) (A : Mark → ℝ) : Prop :=
  ∀ φ : ℝ → ℝ,Continuous φ → Periodic φ → WeakZero (test u₁ A φ)

variable (u₁ : Cohort ps c)
theorem test_ct (h : Continuous A) (r : Continuous φ) (n) :
    ContinuousOn (test u₁ A φ n) (Icc 0 1) := by
  let a := u₁.smooth n
  let p := ps n
  let G (t x) := (dataAt p t).ρ x*(dataAt p t).f x*
    (A (mark p t x)*φ ((path a).forward t x))
  have e := Cubic.joint a first
  have j : Continuous (Function.uncurry G) :=
    (e.cr.mul e.cf).mul ((h.comp (mark_ct a)).mul (r.comp e.cy))
  have l : Continuous (fun t => prim (G t) p.shape.period) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' j _ _
  exact p.alpha_ct.mul (l.comp_continuousOn p.lipschitz.1.continuousOn)

theorem test_ing (h : Continuous A) (r : Continuous φ) (n) :
    Integrable (test u₁ A φ n) clockVol :=
  ((test_ct u₁ h r n).intervalIntegrable_of_Icc zero_le_one).1

theorem test_bound (a : Continuous A) (b : Continuous φ) (l : 0≤B)
    (e : ∀ z∈ForceTest.box 0 M,∀ y,|A z*φ y|≤B) (n) (i : s∈Icc 0 1) :
    |test u₁ A φ n s|≤√((ps n).alpha s)*amp T M*B := by
  let t := (ps n).phys s
  have h := u₁.smooth n
  have p : Continuous (mark (ps n) t) :=
    ((dataAt (ps n) t).cu).prodMk (((dataAt (ps n) t).cp).prodMk
      (tangent_smooth (curveAt (ps n) t).smooth (curveAt (ps n) t).regular).continuous)
  have q : Continuous ((path h).forward t) :=
    ((path h).atTime t).cc.add continuous_const
  unfold test
  refine value_cap (ps n) i l ?_ ?_
  · exact (a.comp p).mul (b.comp q)
  exact
    (fun x => e _ (contains ((ps n).within i) x) ((path h).forward t x))

theorem diff_estimate (a : Continuous A) (d : Continuous D₀) (b : Continuous φ)
    (f : Continuous ψ) (l : 0≤B) (e : ∀ z∈ForceTest.box 0 M,∀ y,|A z*φ y-D₀ z*ψ y|≤B)
    (n) (i : s∈Icc 0 1) :
    |test u₁ A φ n s-test u₁ D₀ ψ n s|≤√((ps n).alpha s)*amp T M*B := by
  let t := (ps n).phys s
  have h := u₁.smooth n
  have p : Continuous (mark (ps n) t) :=
    ((dataAt (ps n) t).cu).prodMk (((dataAt (ps n) t).cp).prodMk
      (tangent_smooth (curveAt (ps n) t).smooth (curveAt (ps n) t).regular).continuous)
  have q : Continuous ((path h).forward t) :=
    ((path h).atTime t).cc.add continuous_const
  have j : Continuous (fun x => A (mark (ps n) t x)*φ ((path h).forward t x)) :=
    (a.comp p).mul (b.comp q)
  have k : Continuous (fun x => D₀ (mark (ps n) t x)*ψ ((path h).forward t x)) :=
    (d.comp p).mul (f.comp q)
  unfold test
  rw [value_sub (ps n) s (show Continuous (fun x => A (mark (ps n) ((ps n).phys s) x)*φ ((path (u₁.smooth n)).forward ((ps n).phys s) x)) from j) (show Continuous (fun x => D₀ (mark (ps n) ((ps n).phys s) x)*ψ ((path (u₁.smooth n)).forward ((ps n).phys s) x)) from k)]
  exact value_cap (ps n) i l (j.sub k)
    (fun x => e _ (contains ((ps n).within i) x) ((path h).forward t x))

end Angular

end

/-! ## Weak angular identity across zero stress -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T D r z : ℝ} {p : Flow T K M}

open Complex (I)
namespace Angular
open Oscillation.Rotor.Moments Testing Label.ForceTest
variable {p₀ : Flow T K M} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
  {Y₁ Y₂ : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {u₁ : Cohort ps c}
  {B : ℝ} {A D₀ : Mark → ℝ} {φ ψ : ℝ → ℝ}

variable (u₁ : Cohort ps c)
theorem spatial_extension (a : Continuous A)
    (l : ∀ w : Cubic.Test,WeakZero (test u₁ A w.value)) : Vanish u₁ A := by
  obtain ⟨K,k,v⟩ := mark_bound a 0 M
  have m := normK_pos T M
  intro φ b p
  apply stable (test_ing u₁ a b)
  intro δ d
  let e := δ/(normK T M*K+1)
  have q : 0<e := by unfold e;positivity
  obtain ⟨w,r⟩ := approx_test b p q
  refine ⟨_,l w,fun n s i => ?_⟩
  have y (z) (j : z∈ForceTest.box 0 M) (t : ℝ) : |A z*φ t-A z*w.value t|≤K*e := by
    rw [←mul_sub,abs_mul]
    exact mul_le_mul (v z j) (r t) (abs_nonneg _) (by linarith)
  apply (diff_estimate u₁ a a b w.cv (by positivity) y n i).trans
  apply (mul_le_mul_of_nonneg_right (norm_le _ _) (by positivity)).trans
  have z : (normK T M*K+1)*e=δ := mul_div_cancel₀ _ (by positivity)
  linarith only [z,q]

theorem angular (u₁ : Cohort ps c) (l : Projection) (v : Jet) :
    Vanish u₁ (cubicSymbol l v) := by
  have a := symbol_ct l v
  apply spatial_extension u₁ a
  intro w
  obtain ⟨K,p,b⟩ := mark_bound a 0 M
  obtain ⟨L,q,d⟩ := phi_bound w.cv w.pv
  have e (z) (r : z∈ForceTest.box 0 M) (t) : |cubicSymbol l v z*w.value t|≤K*L := by
    rw [abs_mul]
    exact mul_le_mul (b z r) (d _) (abs_nonneg _) (by linarith)
  apply of_primitive (test_ct u₁ a w.cv) (C:=normK T M*(K*L))
  · intro n t i
    exact (test_bound u₁ a w.cv (by positivity) e n i).trans
      (mul_le_mul_of_nonneg_right (norm_le _ _) (by positivity))
  intro x h
  have u := (cancel l v w u₁).tendsto_at h
  have j (n) : test u₁ (cubicSymbol l v) w.value n=signal l v w u₁ n := by
    funext s
    unfold test value signal Cubic.integral
    dsimp only
    apply congrArg ((ps n).alpha s*·)
    apply congrArg (fun f => prim f (ps n).shape.period)
    funext y
    simp only [Cubic.Row.mainTerm,Cubic.main,cubicSymbol,angleAt,ForceTest.axis,side,mark,
      Cubic.Row.angle,Cubic.Row.labelY,Cubic.coord,Cubic.row,lane,component,normal,Path.forward,path]
    ring
  simp only [j]
  exact u

end Angular

end

/-! ## Uniform closure of the angular tests -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T D r z : ℝ} {p : Flow T K M}

open Complex (I)
namespace Angular
open Oscillation.Rotor.Moments Testing Label.ForceTest
variable {p₀ : Flow T K M} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
  {Y₁ Y₂ : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {u₁ : Cohort ps c}
  {B : ℝ} {A D₀ : Mark → ℝ} {φ ψ : ℝ → ℝ}

theorem ct_args (u₁ : Cohort ps c) (n : ℕ) (s : ℝ) (a : Continuous A) (b : Continuous φ) :
    Continuous (fun x => A (mark (ps n) ((ps n).phys s) x)*
      φ ((path (u₁.smooth n)).forward ((ps n).phys s) x)) := by
  let t := (ps n).phys s
  have p : Continuous (mark (ps n) t) :=
    ((dataAt (ps n) t).cu).prodMk (((dataAt (ps n) t).cp).prodMk
      (tangent_smooth (curveAt (ps n) t).smooth (curveAt (ps n) t).regular).continuous)
  have q : Continuous ((path (u₁.smooth n)).forward t) :=
    ((path (u₁.smooth n)).atTime t).cc.add continuous_const
  exact (a.comp p).mul (b.comp q)

theorem zero : Vanish u₁ (fun _ => 0) := by
  intro φ _ _
  unfold test value prim
  simp only [zero_mul,mul_zero,intervalIntegral.integral_zero]
  exact ⟨fun _ => integrable_zero _ _ _,fun _ _ => by simp⟩

theorem Vanish.add (a : Continuous A) (d : Continuous D₀) (i : Vanish u₁ A) (j : Vanish u₁ D₀) :
    Vanish u₁ (fun z => A z+D₀ z) := by
  intro φ b p
  have e : test u₁ (fun z => A z+D₀ z) φ = fun n t => test u₁ A φ n t+test u₁ D₀ φ n t := by
    funext n t
    let z := dataAt (ps n) ((ps n).phys t)
    have r := z.cr.mul z.df.continuous
    have g := r.mul (ct_args u₁ n t a b)
    have k := r.mul (ct_args u₁ n t d b)
    simp only [test,value,prim,add_mul,mul_add]
    rw [intervalIntegral.integral_add
      (f:=fun x => z.ρ x*z.f x*(A (mark (ps n) ((ps n).phys t) x)*φ ((path (u₁.smooth n)).forward ((ps n).phys t) x)))
      (g:=fun x => z.ρ x*z.f x*(D₀ (mark (ps n) ((ps n).phys t) x)*φ ((path (u₁.smooth n)).forward ((ps n).phys t) x)))
      (g.intervalIntegrable _ _) (k.intervalIntegrable _ _),mul_add]
  rw [e]
  exact (i φ b p).add (j φ b p)

theorem Vanish.mul (i : Vanish u₁ A) (r : ℝ) : Vanish u₁ (fun z => r*A z) := by
  intro φ b p
  have e : test u₁ (fun z => r*A z) φ = test u₁ A (fun t => r*φ t) := by
    funext n t
    simp only [test,mul_assoc,mul_left_comm r]
  rw [e]
  exact i _ (continuous_const.mul b) (fun y => by simp only [p y])

theorem closure (h : Continuous A) (q : ∀ e : ℝ,0<e →
    ∃ D₀ : Mark → ℝ, Continuous D₀ ∧ Vanish u₁ D₀ ∧ ∀ z∈ForceTest.box 0 M,|A z-D₀ z|≤e) :
    Vanish u₁ A := by
  intro φ a b
  obtain ⟨K,p,l⟩ := phi_bound a b
  have m := normK_pos T M
  apply stable (test_ing u₁ h a)
  intro δ i
  let d := δ/(normK T M*K+1)
  have s : 0<d := by unfold d;positivity
  obtain ⟨D₀,r,v,w⟩ := q d s
  refine ⟨_,v _ a b,fun n t u => ?_⟩
  have e (z) (j : z∈ForceTest.box 0 M) (x) : |A z*φ x-D₀ z*φ x|≤d*K := by
    rw [←sub_mul,abs_mul]
    exact mul_le_mul (w z j) (l _) (abs_nonneg _) s.le
  apply (diff_estimate u₁ h r a a (by positivity) e n u).trans
  apply (mul_le_mul_of_nonneg_right (norm_le _ _) (by positivity)).trans
  have z : (normK T M*K+1)*d=δ := mul_div_cancel₀ _ (by positivity)
  linarith only [z,s]

end Angular

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Angular.contains
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Angular.diff_estimate
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Angular.angular
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Angular.closure
