import LengthGrowth.LongChords.ZeroProjection

/-! # Force tests at the physical material label -/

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

open Equation Average Oscillation.Rotor
variable {A₁ : Mark → ℝ} {f g W₁ W₂ : ℝ → ℝ}
variable {J : Projection} {Y U : ℝ → ℝ → ℝ}

def frameAt (u₁ : Cohort ps c) (l : Projection) (n : ℕ) (s) (i : s∈Icc 0 1) :
    Axis (limitSize c M) (scale (k₁ n)) (sampleMass (ps n) s) :=
  atTime (u₁.smooth n) (u₁.base n) (u₁.small n) l ((ps n).within i)

theorem frame_cost (u₁ : Cohort ps c) (n s i) :
    (frameAt u₁ first n s i).cost=(ps n).loss ((ps n).phys s) :=
  (slice (u₁.smooth n) (u₁.base n) (u₁.small n) first ((ps n).within i)).cost.symm

def stamped (u₁ : Cohort ps c) (n : ℕ) (s y : ℝ) :=
  let t := (ps n).phys s
  mark (ps n) t ((path (u₁.smooth n)).index t y)

theorem stamped_ct (u₁ : Cohort ps c) (n s) : Continuous (stamped u₁ n s) :=
  by
    let t := (ps n).phys s
    let d := path (u₁.smooth n)
    have v : Continuous (d.index t) := (d.atTime t).cp (d.offset t)
    have a : Continuous (mark (ps n) t) :=
      (dataAt (ps n) t).cu.prodMk ((dataAt (ps n) t).cp.prodMk
        (tangent_smooth (curveAt (ps n) t).smooth (curveAt (ps n) t).regular).continuous)
    exact a.comp v

def weighted (w : Axis K ε m) (f : ℝ → ℝ) (x) := w.g x*w.f x*f x

theorem weighted_ct (w : Axis K ε m) (a : Continuous f) :
    Continuous (weighted w f) := (w.cg.mul w.df.continuous).mul a

theorem read_test (u₁ : Cohort ps c) (J : Projection) (i : Continuous A₁)
    (h : Continuous φ) (l : Periodic φ) (n s k) :
    test u₁ A₁ φ n s = (ps n).alpha s*pair φ
      (weighted (frameAt u₁ J n s k) (A₁ ∘ stamped u₁ n s)) := by
  let p := ps n
  let a := u₁.smooth n
  let t := p.phys s
  let w := dataAt p t
  let d := path a
  let F (x) := w.ρ x*w.f x*(A₁ (mark p t x)*φ (d.forward t x))
  have j : Continuous F :=
    (w.cr.mul w.df.continuous).mul ((i.comp ((mark_ct a).comp
      (continuous_const.prodMk continuous_id))).mul
        (h.comp (((d.atTime t).cc).add continuous_const)))
  have r : Function.Periodic F p.shape.period := by
    intro x
    have e : mark p t (x+p.shape.period)=mark p t x := by
      exact Prod.ext (w.pu x) (Prod.ext (w.pp x)
        (tangent_periodic (curveAt p t).smooth (curveAt p t).periodic x))
    have g : d.forward t (x+p.shape.period)=d.forward t x+1 := by
      change (d.atTime t).code (x+(ps n).shape.period)+_=_
      rw [(d.atTime t).one,Path.forward,add_right_comm]
    unfold F
    rw [w.pr,w.pf,e,g,l]
  change p.alpha s*prim F p.shape.period=_
  rw [←w.density.pull_total (d.offset t) j r]
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  change F (d.index t x)*w.density.jac (d.offset t) x =
    φ x*(w.ρ (d.index t x)*w.density.jac (d.offset t) x*w.f (d.index t x)*
      A₁ (mark p t (d.index t x)))
  unfold F
  rw [d.right]
  ring

theorem size_mark (u₁ : Cohort ps c) (J : Projection) (n s k y) :
    ‖forceVector (stamped u₁ n s y)‖=(frameAt u₁ J n s k).root y^2 := by
  let p := ps n
  let t := p.phys s
  let x := (path (u₁.smooth n)).index t y
  have i : 0<k₁ n := p.zoom
  rw [stamped,physical,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    one_div,inv_mul_eq_div,Axis.root,Real.sq_sqrt (Real.sqrt_nonneg _)]
  exact (Geometry.radius (curveAt p t) p.zoom x).symm

theorem defect_mark (u₁ : Cohort ps c) (J : Projection) (n s k y) :
    let w := frameAt u₁ J n s k
    defect J (stamped u₁ n s y)=
      3*w.energy y*w.N y+2*w.p y*w.T y-3*mean*(w.root y^2*w.N y) := by
  intro w
  simp only [defect,transfer,map_sub,map_add,map_smul,smul_eq_mul,size_mark u₁ J n s k]
  change 3*w.energy y*w.N y+2*w.p y*w.T y-3*mean*w.root y^2*w.N y=_
  ring

theorem torque_mark (u₁ : Cohort ps c) (J : Projection) (n s k y) :
    torque J (stamped u₁ n s y)=(frameAt u₁ J n s k).root y^2*(frameAt u₁ J n s k).N y := by
  rw [torque,size_mark u₁ J n s k]
  rfl

end Angular

end

/-! ## Weak convergence of the traction for bounded losses -/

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

open Equation Average Oscillation.Rotor
variable {A₁ : Mark → ℝ} {f g W₁ W₂ : ℝ → ℝ}
variable {J : Projection} {Y U : ℝ → ℝ → ℝ}

variable {e₂ m₂ : ℕ → ℝ} {w : ∀ n,Axis K (e₂ n) (m₂ n)} {F : ℕ → ℝ → ℝ}
def traction (a : Axis K ε m) (x) := a.g x*a.f x*a.N x

theorem traction_ct (a : Axis K ε m) : Continuous (traction a) := (a.cg.mul a.df.continuous).mul a.cn

theorem traction_size (a : Axis K ε m) : norm₁ (traction a)≤K+a.cost := by
  have e : Continuous (fun x => a.g x+a.g x*a.f x^2) := a.cg.add a.continuous_cost
  refine (total_mon (traction_ct a).abs e ?_).trans ?_
  · intro x
    rw [traction,abs_mul,abs_mul,abs_of_pos (a.pg' x),mul_assoc]
    have u : |a.f x| * |a.N x|≤1+a.f x^2 := by
      apply (mul_le_of_le_one_right (abs_nonneg _) (a.boundN x)).trans
      nlinarith [sq_abs (a.f x),sq_nonneg (|a.f x|-1/2)]
    simpa only [mul_add,mul_one] using mul_le_mul_of_nonneg_left u (a.pg' x).le
  unfold total
  rw [intervalIntegral.integral_add (a.cg.intervalIntegrable _ _) (a.continuous_cost.intervalIntegrable _ _)]
  exact add_le_add_left a.length _

theorem parts (a : Axis K ε m) (b : ContDiff ℝ 1 f) :
    pair f (fun x => a.g x*a.f x*a.N x) = Frenet.functional a.raw f := by
  have v : Continuous (fun x => a.g x*a.f x*a.N x) :=
    (a.cg.mul a.df.continuous).mul a.cn
  exact intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    b.continuous.continuousOn a.craw.continuousOn
    (fun x _ => (b.differentiable (by decide) x).hasDerivAt)
    (fun x _ => a.dw x) ((b.continuous_deriv le_rfl).intervalIntegrable _ _)
    (v.intervalIntegrable _ _)

theorem derivative_limit (p : Slow (fun n => (w n).raw) W₁)
    (a : ContDiff ℝ 1 f) :
    Tendsto (fun n => pair f (fun x => (w n).g x*(w n).f x*(w n).N x))
      atTop (𝓝 (Frenet.functional W₁ f)) := by
  simp only [parts _ a,Frenet.functional]
  exact (((p.uniform.tendsto_at (right_mem_Icc.mpr zero_le_one)).const_mul _).sub
    ((p.uniform.tendsto_at (left_mem_Icc.mpr zero_le_one)).const_mul _)).sub
    (p.law.test (fixed (a.continuous_deriv le_rfl)))

theorem traction_limit (p : Slow (fun n => (w n).raw) W₁) (h : AbsolutelyContinuousOnInterval W₁ 0 1)
    (d : ∀ n,(w n).cost≤D) (j : Slow F f) :
    Tendsto (fun n => pair (F n) (traction (w n))) atTop (𝓝 (pair f (deriv W₁))) := by
  apply moving_pair j (fun n => traction_ct (w n)) h.intervalIntegrable_deriv
    (fun n => (traction_size (w n)).trans (add_le_add_right (d n) _))
  intro ψ b
  have e : Frenet.functional W₁ ψ=pair ψ (deriv W₁) :=
    (b.contDiffOn.absolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul h).symm
  rw [←e]
  exact derivative_limit p b

end Angular

end

/-! ## Weighted traction tests in the bending coordinate -/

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

open Equation Average Oscillation.Rotor
variable {A₁ : Mark → ℝ} {f g W₁ W₂ : ℝ → ℝ}
variable {J : Projection} {Y U : ℝ → ℝ → ℝ}

def power (u₁ : Cohort ps c) (J : Projection) (φ : ℝ → ℝ) (n : ℕ) (s) :=
  test u₁ (torque J) φ n s/(ps n).alpha s

theorem power_ct (u₁ : Cohort ps c) (J : Projection) (h : Continuous φ) (n) :
    ContinuousOn (power u₁ J φ n) (Icc 0 1) :=
  (test_ct u₁ (torque_ct J) h n).div (ps n).alpha_ct (fun s _ => (alpha_positive _ s).ne')

theorem power_eq (u₁ : Cohort ps c) (J : Projection) (h : Continuous φ) (l : Periodic φ)
    (n s k) :
    power u₁ J φ n s =
      pair (testWeight φ (frameAt u₁ first n s k).root) (traction (frameAt u₁ J n s k)) := by
  rw [power,read_test u₁ J (torque_ct J) h l n s k,mul_div_cancel_left₀ _ (alpha_positive _ s).ne']
  apply intervalIntegral.integral_congr
  intro x _
  have b : (frameAt u₁ first n s k).root=(frameAt u₁ J n s k).root := rfl
  simp only [weighted,Function.comp_apply,torque_mark u₁ J n s k,testWeight,traction,b]
  ring

theorem power_bound (u₁ : Cohort ps c) (J : Projection)
    (h : Continuous φ) (l : Periodic φ) :
    ∃ B : ℝ,∀ n s,s∈Icc 0 1 → (ps n).alpha s*(power u₁ J φ n s)^2≤B := by
  obtain ⟨H,e,k⟩ := mark_bound (torque_ct J) 0 M
  obtain ⟨L,r,y⟩ := phi_bound h l
  refine ⟨(amp T M*(H*L))^2,?_⟩
  intro n s i
  have v := test_bound u₁ (torque_ct J) h (B:=H*L) (by positivity) (fun z j x => by
    rw [abs_mul]
    exact mul_le_mul (k z j) (y x) (abs_nonneg _) (by linarith)) n i
  have a := alpha_positive (ps n) s
  rw [mul_assoc] at v
  have d := pow_le_pow_left₀ (abs_nonneg _) v 2
  rw [sq_abs,mul_pow,Real.sq_sqrt a.le] at d
  unfold power
  field_simp
  linarith only [d]

def workAt (m₁ : ℝ → ℝ) (Y₁ Y₂ U : ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (s) :=
  pair (testWeight φ (amplitude (fieldX m₁ Y₁ Y₂ s) (fieldY m₁ Y₁ Y₂ s))) (deriv (U s))

end Angular

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Angular.frame_cost
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Angular.read_test
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Angular.defect_mark
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Angular.traction_limit
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Angular.power_eq
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Angular.power_bound
