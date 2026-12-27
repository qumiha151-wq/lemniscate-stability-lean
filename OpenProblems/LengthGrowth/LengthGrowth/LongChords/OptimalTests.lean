import LengthGrowth.LongChords.StressRegularity

/-! # Optimization in the stress frame and continuous nonnegative weights -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace LengthGrowth
namespace LongChords

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Dissipation
open Label Label.Geometry Average
variable {B : ℝ} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ}

namespace Gradient
open Frenet Phase.Time Evolution.IntervalTests
variable {W₁ W₂ : ℝ → ℝ} {B : ℝ}

variable {R₀ : ℝ → ℝ} {α : ℝ} {L₁ : Field → ℝ}

theorem sq_add (a : Phase.Sq 1 f) (b : Phase.Sq 1 g) :
    Phase.Sq 1 (fun x => f x+g x) := by
  refine ⟨a.1.add b.1,?_⟩
  convert! ((a.2.add b.2).add ((a.prod b).const_mul 2)) using 1
  funext x
  ring

theorem sq_sub (a : Phase.Sq 1 f) (b : Phase.Sq 1 g) :
    Phase.Sq 1 (fun x => f x-g x) := by
  refine ⟨a.1.sub b.1,?_⟩
  convert! ((a.2.add b.2).sub ((a.prod b).const_mul 2)) using 1
  funext x
  ring

theorem sq_mul (a : Phase.Sq 1 f) (b : Continuous g) : Phase.Sq 1 (fun x => f x*g x) := by
  refine ⟨a.1.mul_continuousOn b.continuousOn,?_⟩
  simp only [mul_pow]
  exact a.2.mul_continuousOn (b.pow 2).continuousOn

theorem approx_sq (a : Phase.Sq 1 f) :
    ∃ v : ℕ → ℝ → ℝ,(∀ n,ContDiff ℝ 1 (v n)) ∧
      Tendsto (fun n => total (fun x => (v n x-f x)^2)) atTop (𝓝 0) := by
  obtain ⟨v,i,d⟩ := approximate (embed 1 f)
  have u := (d.dist (tendsto_const_nhds (x:=embed 1 f))).pow 2
  simp only [dist_self,zero_pow (by decide : 2≠0)] at u
  refine ⟨v,i,u.congr' (Eventually.of_forall fun n => ?_)⟩
  exact metric_gap zero_lt_one (ct_sq (i n).continuous) a

theorem density_ct (a : Data m R₀ W₁ W₂) : Continuous (density m R₀) :=
  continuous_const.div (continuous_const.mul (a.root.pow 2))
    (fun x => mul_ne_zero Oscillation.Rotor.cycle.mean_pos.ne' (pow_ne_zero _ (a.pos x).ne'))
theorem density_pos (a : Data m R₀ W₁ W₂) (x) : 0<density m R₀ x :=
  div_pos a.mass (mul_pos Oscillation.Rotor.cycle.mean_pos (pow_pos (a.pos x) _))

theorem directions (a : Data m R₀ W₁ W₂) :
    Continuous (fun x => W₁ x/R₀ x^2) ∧ Continuous (fun x => W₂ x/R₀ x^2) :=
  ⟨a.one.div (a.root.pow 2) (fun x => pow_ne_zero _ (a.pos x).ne'),
    a.two.div (a.root.pow 2) (fun x => pow_ne_zero _ (a.pos x).ne')⟩

theorem unit (a : Data m R₀ W₁ W₂) (r : R₀=magnitude W₁ W₂) (x) :
    (W₁ x/R₀ x^2)^2+(W₂ x/R₀ x^2)^2=1 := by
  have p := a.pos x
  have k : R₀ x^4=W₁ x^2+W₂ x^2 := by
    rw [r,magnitude,show 4=2*2 by rfl,pow_mul,
      Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt (by positivity)]
  field_simp
  linarith only [k]
end Gradient
end Dissipation
end Material
end Recovery

end

/-! ## Optimal stress components and a quadratic error estimate -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Dissipation
open Label Label.Geometry Average
variable {B : ℝ} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ}

namespace Gradient
open Frenet Phase.Time Evolution.IntervalTests
variable {W₁ W₂ : ℝ → ℝ} {B : ℝ}

variable {R₀ : ℝ → ℝ} {α : ℝ} {L₁ : Field → ℝ}

def squareCost (m : ℝ) (R₀ W₁ W₂ : ℝ → ℝ) (x) :=
  let a := parallelPart R₀ W₁ W₂ (deriv W₁) (deriv W₂) x
  let b := transversePart R₀ W₁ W₂ (deriv W₁) (deriv W₂) x
  (1/density m R₀ x)*((3/2)*a^2 + 3*b^2)

def opt1 (m : ℝ) (R₀ W₁ W₂ : ℝ → ℝ) (x) :=
  let a := parallelPart R₀ W₁ W₂ (deriv W₁) (deriv W₂) x
  let b := transversePart R₀ W₁ W₂ (deriv W₁) (deriv W₂) x
  (a*(3/(2*density m R₀ x)))*(W₁ x/R₀ x^2) -
    (b*(3/density m R₀ x))*(W₂ x/R₀ x^2)
def opt2 (m : ℝ) (R₀ W₁ W₂ : ℝ → ℝ) (x) :=
  let a := parallelPart R₀ W₁ W₂ (deriv W₁) (deriv W₂) x
  let b := transversePart R₀ W₁ W₂ (deriv W₁) (deriv W₂) x
  (a*(3/(2*density m R₀ x)))*(W₂ x/R₀ x^2) +
    (b*(3/density m R₀ x))*(W₁ x/R₀ x^2)

theorem admissible (a : Data m R₀ W₁ W₂) (h : Phase.AC2 1 W₁) (j : Phase.AC2 1 W₂) :
    Phase.Sq 1 (opt1 m R₀ W₁ W₂) ∧ Phase.Sq 1 (opt2 m R₀ W₁ W₂) ∧
    IntervalIntegrable (squareCost m R₀ W₁ W₂) volume 0 1 := by
  obtain ⟨l,r⟩ := directions a
  have u := sq_add (sq_mul h.sq l) (sq_mul j.sq r)
  have v := sq_sub (sq_mul j.sq l) (sq_mul h.sq r)
  have d := density_ct a
  have p (x) := (density_pos a x).ne'
  have a₁ := sq_mul u (show Continuous (fun x => 3/(2*density m R₀ x)) from
    continuous_const.div (continuous_const.mul d) (fun x => mul_ne_zero two_ne_zero (p x)))
  have b₁ := sq_mul v (show Continuous (fun x => 3/density m R₀ x) from continuous_const.div d p)
  exact ⟨sq_sub (sq_mul a₁ l) (sq_mul b₁ r),sq_add (sq_mul a₁ r) (sq_mul b₁ l),
    ((u.2.const_mul (3/2)).add (v.2.const_mul 3)).continuousOn_mul
      (show Continuous (fun x => 1/density m R₀ x) from continuous_const.div d p).continuousOn⟩

theorem diagonal_bound {x y u v d f g : ℝ} (p : 0<d) (n : x^2+y^2=1) :
    let a := u*x+v*y
    let b := v*x-u*y
    let f₀ := (a*(3/(2*d)))*x-(b*(3/d))*y
    let g₀ := (a*(3/(2*d)))*y+(b*(3/d))*x
    1/d*((3/2)*a^2+3*b^2) ≤
      (2*(f*u+g*v)-d/3*(2*(f*x+g*y)^2+(g*x-f*y)^2))+
      2*d/3*((f-f₀)^2+(g-g₀)^2) := by
  intro a b f₀ g₀
  have w : f*u+g*v=(f*x+g*y)*a+(g*x-f*y)*b := by
    unfold a b
    linear_combination -(f*u+g*v)*n
  have l : (f-f₀)*x+(g-g₀)*y=f*x+g*y-a*(3/(2*d)) := by
    unfold f₀ g₀
    linear_combination -(a*(3/(2*d)))*n
  have r : (g-g₀)*x-(f-f₀)*y=g*x-f*y-b*(3/d) := by
    unfold f₀ g₀
    linear_combination -(b*(3/d))*n
  have e : (f-f₀)^2+(g-g₀)^2 =
      ((f-f₀)*x+(g-g₀)*y)^2+((g-g₀)*x-(f-f₀)*y)^2 := by
    linear_combination -((f-f₀)^2+(g-g₀)^2)*n
  rw [e,l,r,w]
  have b₀ := mul_nonneg (show 0≤d/3 from by positivity) (sq_nonneg (g*x-f*y-b*(3/d)))
  convert! add_le_add_right b₀ (1/d*((3/2)*a^2+3*b^2)) using 1
  · ring
  field_simp
  ring
end Gradient
end Dissipation
end Material
end Recovery

end

/-! ## Integrated error for the optimal vector test -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Dissipation
open Label Label.Geometry Average
variable {B : ℝ} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ}

namespace Gradient
open Frenet Phase.Time Evolution.IntervalTests
variable {W₁ W₂ : ℝ → ℝ} {B : ℝ}

variable {R₀ : ℝ → ℝ} {α : ℝ} {L₁ : Field → ℝ}

def output (m : ℝ) (R₀ W₁ W₂ f g q : ℝ → ℝ) (x) :=
  q x*(2*(f x*deriv W₁ x+g x*deriv W₂ x)-normalForm m R₀ W₁ W₂ f g x)

theorem work_integral (a : Data m R₀ W₁ W₂) (h : Phase.AC2 1 W₁) (j : Phase.AC2 1 W₂)
    (i : ContDiff ℝ 1 f) (l : ContDiff ℝ 1 g) (y : ContDiff ℝ 1 q) :
    IntervalIntegrable (output m R₀ W₁ W₂ f g q) volume 0 1 ∧
      total (output m R₀ W₁ W₂ f g q)=dualValue m R₀ W₁ W₂ f g q := by
  have u : IntervalIntegrable (fun x => q x*f x*deriv W₁ x) volume 0 1 :=
    h.sq.1.continuousOn_mul (y.continuous.mul i.continuous).continuousOn
  have v : IntervalIntegrable (fun x => q x*g x*deriv W₂ x) volume 0 1 :=
    j.sq.1.continuousOn_mul (y.continuous.mul l.continuous).continuousOn
  have w : IntervalIntegrable (fun x => q x*normalForm m R₀ W₁ W₂ f g x) volume 0 1 :=
    (y.continuous.mul (normal_ct a i.continuous l.continuous)).intervalIntegrable _ _
  have eq : output m R₀ W₁ W₂ f g q =
      fun x => 2*(q x*f x*deriv W₁ x+q x*g x*deriv W₂ x)-q x*normalForm m R₀ W₁ W₂ f g x := by
    funext x
    unfold output
    ring
  rw [eq,dualValue,parts h (y.mul i),parts j (y.mul l)]
  refine ⟨((u.add v).const_mul _).sub w,?_⟩
  unfold total Average.pair
  rw [intervalIntegral.integral_sub ((u.add v).const_mul _) w,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add u v]

theorem integrated_bound (a : Data m R₀ W₁ W₂) (r : R₀=magnitude W₁ W₂)
    (h : Phase.AC2 1 W₁) (j : Phase.AC2 1 W₂)
    (i : ContDiff ℝ 1 f) (l : ContDiff ℝ 1 g) (y : ContDiff ℝ 1 q)
    (p : ∀ x∈Icc 0 1,0≤q x) (k : ∀ x∈Icc 0 1,q x*(2*density m R₀ x/3)≤B) :
    Average.pair q (squareCost m R₀ W₁ W₂)≤dualValue m R₀ W₁ W₂ f g q +
      B*(total (fun x => (f x-opt1 m R₀ W₁ W₂ x)^2) +
        total (fun x => (g x-opt2 m R₀ W₁ W₂ x)^2)) := by
  obtain ⟨u,v,o⟩ := admissible a h j
  obtain ⟨w,e⟩ := work_integral a h j i l y
  have c := sq_sub (ct_sq i.continuous) u
  have d := sq_sub (ct_sq l.continuous) v
  rw [←e,total,total,total,←intervalIntegral.integral_add c.2 d.2,
    ←intervalIntegral.integral_const_mul,←intervalIntegral.integral_add w ((c.2.add d.2).const_mul B)]
  apply intervalIntegral.integral_mono_on zero_le_one (o.continuousOn_mul y.continuous.continuousOn)
    (w.add ((c.2.add d.2).const_mul B))
  intro x t
  have l₀ : squareCost m R₀ W₁ W₂ x≤
      (2*(f x*deriv W₁ x+g x*deriv W₂ x)-normalForm m R₀ W₁ W₂ f g x)+
      2*density m R₀ x/3*((f x-opt1 m R₀ W₁ W₂ x)^2+(g x-opt2 m R₀ W₁ W₂ x)^2) :=
    diagonal_bound (u:=deriv W₁ x) (v:=deriv W₂ x) (f:=f x) (g:=g x) (density_pos a x) (unit a r x)
  apply (mul_le_mul_of_nonneg_left l₀ (p x t)).trans
  rw [mul_add,←mul_assoc (q x) (2*density m R₀ x/3)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (k x t) (by positivity))
end Gradient
end Dissipation
end Material
end Recovery

end

/-! ## Taking the optimum and allowing continuous nonnegative weights -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Dissipation
open Label Label.Geometry Average
variable {B : ℝ} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ}

namespace Gradient
open Frenet Phase.Time Evolution.IntervalTests
variable {W₁ W₂ : ℝ → ℝ} {B : ℝ}

variable {R₀ : ℝ → ℝ} {α : ℝ} {L₁ : Field → ℝ}

theorem optimized (a : Data m R₀ W₁ W₂) (r : R₀=magnitude W₁ W₂)
    (h : Phase.AC2 1 W₁) (j : Phase.AC2 1 W₂)
    (v : 0<α) (k : Lower m α R₀ W₁ W₂ L₁)
    (y : ContDiff ℝ 1 q) (p : ∀ x∈Icc 0 1,0≤q x) :
    α*Average.pair q (squareCost m R₀ W₁ W₂)≤L₁ (field q) := by
  obtain ⟨u,w,_⟩ := admissible a h j
  obtain ⟨A,i,e⟩ := approx_sq u
  obtain ⟨G,l,d⟩ := approx_sq w
  have c : Continuous (fun x => q x*(2*density m R₀ x/3)) :=
    y.continuous.mul ((continuous_const.mul (density_ct a)).div_const _)
  obtain ⟨K,h₀⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn c.continuousOn
  have t := (tendsto_const_nhds (x:=α*Average.pair q (squareCost m R₀ W₁ W₂))).sub
    (((e.add d).const_mul K).const_mul α)
  rw [add_zero,mul_zero,mul_zero,sub_zero] at t
  apply le_of_tendsto' t
  intro n
  have z := integrated_bound (B:=K) a r h j (i n) (l n) y p
    (fun x g => le_trans (le_abs_self _) ((Real.norm_eq_abs _).symm.trans_le (h₀ x g)))
  have u₀ := k (A n) (G n) q (i n) (l n) y p
  linarith only [mul_le_mul_of_nonneg_left z v.le,u₀]

theorem positive_approx (b : Continuous q) (j : ∀ x∈Icc 0 1,0≤q x) (e : 0<ε) :
    ∃ f : ℝ → ℝ,ContDiff ℝ 1 f ∧ (∀ x∈Icc 0 1,0≤f x) ∧
      ∀ x∈Icc 0 1, |f x-q x|≤ε := by
  obtain ⟨P,h⟩ := exists_polynomial_near_of_continuousOn 0 1 q b.continuousOn _ (half_pos e)
  refine ⟨fun x => P.eval x+ε/2,(Average.poly P).add contDiff_const,?_,?_⟩
  · intro x i
    linarith only [(abs_lt.mp (h x i)).1,j x i]
  intro x i
  obtain ⟨l,u⟩ := abs_lt.mp (h x i)
  rw [abs_le]
  constructor <;> linarith only [l,u,e]

theorem extend_lower (v : 0<α) (b : 0≤B) (s : Positive B L₁)
    (h : IntervalIntegrable f volume 0 1)
    (k : ∀ g,ContDiff ℝ 1 g → (∀ x∈Icc 0 1,0≤g x) →
      α*Average.pair g f≤L₁ (field g))
    (y : Continuous q) (p : ∀ x∈Icc 0 1,0≤q x) :
    α*Average.pair q f≤L₁ (field q) := by
  by_contra! d
  let K := Average.norm₁ f
  have t : 0≤K := Average.norm₁_nonneg _
  let ε := (α*Average.pair q f-L₁ (field q))/(B+α*K+1)
  have e : 0<ε := div_pos (sub_pos.mpr d) (by positivity)
  obtain ⟨g,a,o,l⟩ := positive_approx y p e
  have i := a.continuous
  have r : dist (field g) (field q)≤ε := by
    rw [dist_eq_norm]
    apply ((field g-field q).norm_le e.le).mpr
    intro x
    rw [Real.norm_eq_abs,ContinuousMap.sub_apply,field_eq i.continuousOn,
      field_eq y.continuousOn]
    exact l _ x.property
  have w := (s.lip _ _).trans (mul_le_mul_of_nonneg_left r b)
  rw [Real.dist_eq] at w
  have z : |Average.pair g f-Average.pair q f|≤ε*K := by
    have ng : IntervalIntegrable (fun x => g x*f x) volume 0 1 :=
      h.continuousOn_mul i.continuousOn
    have nq : IntervalIntegrable (fun x => q x*f x) volume 0 1 :=
      h.continuousOn_mul y.continuousOn
    rw [Average.pair,Average.pair,←intervalIntegral.integral_sub ng nq]
    apply (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
    unfold K Average.norm₁
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on zero_le_one (ng.sub nq).abs (h.abs.const_mul _)
    intro x j
    rw [←sub_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right (l x j) (abs_nonneg _)
  have m : ε*(B+α*K+1)=α*Average.pair q f-L₁ (field q) :=
    div_mul_cancel₀ _ (by positivity)
  linarith only [e,m,k g a o,(abs_le.mp w).2,mul_le_mul_of_nonneg_left (abs_le.mp z).1 v.le]
end Gradient
end Dissipation
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.Gradient.sq_add
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.Gradient.sq_sub
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.Gradient.sq_mul
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.Gradient.approx_sq
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.Gradient.density_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.Gradient.density_pos
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.Gradient.directions
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.Gradient.unit
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.Gradient.admissible
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.Gradient.diagonal_bound
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.Gradient.work_integral
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.Gradient.integrated_bound
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.Gradient.optimized
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.Gradient.positive_approx
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.Gradient.extend_lower
