import LengthGrowth.LongChords.OptimalTests

/-! # The sharp local dissipation inequality at active times -/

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


def size (W₁ W₂ : ℝ → ℝ) (x) := √(W₁ x^2+W₂ x^2)
def dir1 (W₁ W₂ : ℝ → ℝ) (x) := W₁ x/size W₁ W₂ x
def dir2 (W₁ W₂ : ℝ → ℝ) (x) := W₂ x/size W₁ W₂ x

theorem polar_algebra {u v : ℝ} (p : 0<s) (d : s^2=x^2+y^2) :
    let a := u*(x/s)+v*(y/s)
    s^2*(((u*s-x*a)/s^2)^2+((v*s-y*a)/s^2)^2)=(v*(x/s)-u*(y/s))^2 := by
  intro a
  have e : (u*s-x*a)/s^2 = -(y/s)*((v*(x/s)-u*(y/s))/s) := by
    unfold a
    field_simp
    linear_combination u*d
  have i : (v*s-y*a)/s^2 = (x/s)*((v*(x/s)-u*(y/s))/s) := by
    unfold a
    field_simp
    linear_combination v*d
  rw [e,i,mul_pow,mul_pow,neg_sq,←add_mul,div_pow,div_pow,←add_div,add_comm (y^2),←d,
    div_self (pow_ne_zero _ p.ne'),one_mul,div_pow,mul_div_cancel₀ _ (pow_ne_zero _ p.ne')]

theorem size_eq (r : R₀=magnitude W₁ W₂) (x) :
    R₀ x^2=size W₁ W₂ x := by
  rw [r,magnitude,Real.sq_sqrt (Real.sqrt_nonneg _)]
  rfl

theorem polar (a : Data m R₀ W₁ W₂) (r : R₀=magnitude W₁ W₂)
    (i : DifferentiableAt ℝ W₁ x) (j : DifferentiableAt ℝ W₂ x) :
    deriv (size W₁ W₂) x=parallelPart R₀ W₁ W₂ (deriv W₁) (deriv W₂) x ∧
    size W₁ W₂ x^2*((deriv (dir1 W₁ W₂) x)^2+(deriv (dir2 W₁ W₂) x)^2)=
      (transversePart R₀ W₁ W₂ (deriv W₁) (deriv W₂) x)^2 := by
  have p : 0<size W₁ W₂ x := (size_eq r x) ▸ pow_pos (a.pos x) 2
  have d : size W₁ W₂ x^2=W₁ x^2+W₂ x^2 := Real.sq_sqrt (by positivity)
  have h : HasDerivAt (size W₁ W₂) (parallelPart R₀ W₁ W₂ (deriv W₁) (deriv W₂) x) x := by
    convert! ((i.hasDerivAt.pow 2).add (j.hasDerivAt.pow 2)).sqrt (show W₁ x^2+W₂ x^2≠0 from
      d ▸ pow_ne_zero 2 p.ne') using 1
    simp only [parallelPart,size_eq r,size,Pi.add_apply,Pi.pow_apply]
    ring
  refine ⟨h.deriv,?_⟩
  have e : deriv (dir1 W₁ W₂) x = _ := (i.hasDerivAt.div h p.ne').deriv
  have k : deriv (dir2 W₁ W₂) x = _ := (j.hasDerivAt.div h p.ne').deriv
  rw [e,k,parallelPart,transversePart,size_eq r]
  exact polar_algebra p d
end Gradient
end Dissipation
end Material
end Recovery

end

/-! ## The sharp local dissipation inequality at active times -/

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


def polarCost (m : ℝ) (R₀ W₁ W₂ : ℝ → ℝ) (x) :=
  1/density m R₀ x*((3/2)*(deriv (size W₁ W₂) x)^2+
    3*(size W₁ W₂ x)^2*((deriv (dir1 W₁ W₂) x)^2+(deriv (dir2 W₁ W₂) x)^2))

theorem formula (a : Data m R₀ W₁ W₂) (r : R₀=magnitude W₁ W₂)
    (i : Phase.AC2 1 W₁) (j : Phase.AC2 1 W₂) :
    polarCost m R₀ W₁ W₂ =ᵐ[clockVol] squareCost m R₀ W₁ W₂ := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae i.1.ae_differentiableAt,
    ae_restrict_of_ae j.1.ae_differentiableAt] with x d u v
  have b : x∈uIcc (0:ℝ) 1 := Icc_subset_uIcc (Ioc_subset_Icc_self d)
  obtain ⟨l,w⟩ := polar a r (u b) (v b)
  simp only [polarCost,squareCost,l,mul_assoc (3:ℝ),w]

structure Sharp (m α : ℝ) (R₀ W₁ W₂ : ℝ → ℝ) (L₁ : Field → ℝ) : Prop where
  data : Data m R₀ W₁ W₂
  root_eq : R₀=magnitude W₁ W₂
  speed : 0<α
  first : Phase.AC2 1 W₁
  second : Phase.AC2 1 W₂
  integrable : IntervalIntegrable (squareCost m R₀ W₁ W₂) volume 0 1
  identity : polarCost m R₀ W₁ W₂ =ᵐ[clockVol] squareCost m R₀ W₁ W₂
  bound : ∀ q : ℝ → ℝ,Continuous q → (∀ x∈Icc 0 1,0≤q x) →
    α*Average.pair q (squareCost m R₀ W₁ W₂)≤L₁ (field q)

theorem Sharp.polar_bound (e : Sharp m α R₀ W₁ W₂ L₁)
    (y : Continuous q) (p : ∀ x∈Icc 0 1,0≤q x) :
    α*Average.pair q (polarCost m R₀ W₁ W₂)≤L₁ (field q) := by
  have b := e.bound q y p
  unfold Average.pair at b ⊢
  rw [intervalIntegral.integral_of_le zero_le_one] at b ⊢
  refine le_trans (le_of_eq (congrArg (α*·) (integral_congr_ae ?_))) b
  filter_upwards [e.identity] with x h
  exact congrArg (q x*·) h

theorem dissipation {ν : ℝ → Field → ℝ}
    (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (h : Distribution u₁ τ m₁ ν) :
    ∀ᵐ t ∂clockVol,0<deriv τ t → Sharp (m₁ t) (deriv τ t) (limitRoot m₁ Y₁ Y₂ t)
      (limit1 m₁ Y₁ Y₂ t) (limit2 m₁ Y₁ Y₂ t) (ν t) := by
  filter_upwards [h.simultaneous v₁,v₁.clock.supported,ae_restrict_mem measurableSet_Ioc]
    with t k l i
  intro u
  have a := Dissipation.regular v₁ (Ioc_subset_Icc_self i) (l u)
  obtain ⟨j,w⟩ := regularity a u k
  have e := (admissible a j w).2.2
  refine ⟨a,rfl,u,j,w,e,formula a rfl j w,?_⟩
  intro q y p
  exact extend_lower u ((ps 0).span_pos.le.trans (ps 0).span_up) (h.positive t) e
    (fun _ => optimized a rfl j w u k) y p
end Gradient
end Dissipation
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.Gradient.polar_algebra
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.Gradient.size_eq
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.Gradient.polar
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.Gradient.formula
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.Gradient.Sharp.polar_bound
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.Gradient.dissipation
