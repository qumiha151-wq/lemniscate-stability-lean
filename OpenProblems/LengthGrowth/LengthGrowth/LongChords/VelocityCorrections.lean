import LengthGrowth.LongChords.MarkedVelocity

/-! # Divergence and stress work in the exact weak velocity -/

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

namespace Equation
open Label Label.Geometry Label.ForceTest Frenet Average Oscillation.Rotor
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {φ ψ : ℝ → ℝ}
  {A₁ : Mark → ℝ} {B : ℝ}

theorem scaled (φ f : ℝ → ℝ) (a : ℝ) :
    pair φ (fun x => a*f x)=a*pair φ f := by
  simp only [pair,←intervalIntegral.integral_const_mul,mul_left_comm (φ _) a]

theorem separate (h : Continuous φ) (i : Continuous f) (j : Continuous g) :
    pair φ (fun x => f x-g x)=pair φ f-pair φ g := by
  simp only [pair,mul_sub]
  exact intervalIntegral.integral_sub ((h.mul i).intervalIntegrable _ _) ((h.mul j).intervalIntegrable _ _)

theorem loop_parts {f₁ g₁ : ℝ → ℝ} (a : Continuous f) (b : Continuous g)
    (i : Continuous f₁) (j : Continuous g₁)
    (l : ∀ x,HasDerivAt f (f₁ x) x) (r : ∀ x,HasDerivAt g (g₁ x) x)
    (p : f 1*g 1=f 0*g 0) : pair f g₁= -pair f₁ g := by
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    a.continuousOn b.continuousOn (fun x _ => l x) (fun x _ => r x)
    (i.intervalIntegrable (0:ℝ) 1) (j.intervalIntegrable _ _)
  simpa only [pair,p,sub_self,zero_sub] using h

theorem bdry (l : Periodic φ) : φ 1=φ 0 := by simpa using l 0

def transport (w : Axis c K ε m) (x) := w.q x*w.tangent x

theorem cq₀ (w : Axis c K ε m) : Continuous w.q :=
  continuous_iff_continuousAt.mpr fun x => (w.dq x).continuousAt

theorem transport_ct (w : Axis c K ε m) : Continuous (transport w) :=
  (cq₀ w).mul (w.cg.mul w.ct)

theorem velocity_parts (w : Axis c K ε m) (h : ContDiff ℝ 1 φ) (l : Periodic φ) :
    pair φ w.speed = pair φ (transport w)+pair φ w.U₀ - ε*pair (deriv φ) w.U₁ := by
  have a : w.speed=fun x => (transport w x+w.U₀ x)+ε*deriv w.U₁ x :=
    funext w.exact_velocity
  have b : Continuous w.U₁ := ((w.cu.mul w.ct).mul w.df.continuous).div_const _
  have p : Periodic w.U₁ := fun x => by simp only [Axis.U₁,w.pu x,w.pt x,w.pf x]
  have e := loop_parts h.continuous b (h.continuous_deriv le_rfl) w.cU₁
    (fun x => (h.differentiable (by decide) x).hasDerivAt) (fun x => (w.dU x).differentiableAt.hasDerivAt)
    (by rw [bdry l,bdry p])
  have t := transport_ct w
  rw [a,pair_add (f:=fun x => transport w x+w.U₀ x) (g:=fun x => ε*deriv w.U₁ x) h.continuous (t.add w.cU₀) (continuous_const.mul w.cU₁),
    pair_add h.continuous t w.cU₀,scaled,e,mul_neg,sub_eq_add_neg]
end Equation
end Material
end Recovery

end

/-! ## Leading material force and projected stress work -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Equation
open Label Label.Geometry Label.ForceTest Frenet Average Oscillation.Rotor
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {φ ψ : ℝ → ℝ}
  {A₁ : Mark → ℝ} {B : ℝ}

def film (u₁ : Batch ps c C) (J : Projection) (n s k) (A₁ : Mark → ℝ) :=
  weighted (frameAt u₁ J n s k) (A₁ ∘ stamped u₁ n s)

theorem film_ct (u₁ : Batch ps c C) (J : Projection) (n s k) (a : Continuous A₁) :
    Continuous (film u₁ J n s k A₁) :=
  weighted_ct _ (a.comp (stamped_ct _ _ _))

theorem velocity_zero (u₁ : Batch ps c C) (J : Projection) (n s k)
    (h : Continuous φ) (l : Periodic φ) :
    (ps n).alpha s*pair φ (frameAt u₁ J n s k).U₀ =
      -(test u₁ (defect J) φ n s + 3*mean*test u₁ (torque J) φ n s +
        scale (k₁ n)^2*test u₁ (normalMark J) φ n s)/sampleMass (ps n) s := by
  let w := frameAt u₁ J n s k
  let F := film u₁ J n s k
  let r := scale (k₁ n)
  let m := sampleMass (ps n) s
  have p : w.U₀=fun x => (-1/m)*((F (defect J) x+3*mean*F (torque J) x)+r^2*F (normalMark J) x) := by
    funext x
    simp only [F,film,weighted,Function.comp_apply,defect_mark u₁ J n s k,torque_mark u₁ J n s k]
    change -(w.g x*((3*w.energy x+r^2)*w.N x+2*w.p x*w.T x)*w.f x)/m=
      (-1/m)*((w.g x*w.f x*(3*w.energy x*w.N x+2*w.p x*w.T x-3*mean*(w.root x^2*w.N x))+
        3*mean*(w.g x*w.f x*(w.root x^2*w.N x)))+r^2*(w.g x*w.f x*w.N x))
    ring
  have e := film_ct u₁ J n s k (defect_ct J)
  have b := continuous_const (y:=3*mean) |>.mul (film_ct u₁ J n s k (torque_ct J))
  have d := continuous_const (y:=r^2) |>.mul (film_ct u₁ J n s k (normal_ct J))
  erw [p,scaled,pair_add h (e.add b) d,pair_add h e b,scaled,scaled,
    read_test u₁ J (defect_ct J) h l n s k,read_test u₁ J (torque_ct J) h l n s k,
    read_test u₁ J (normal_ct J) h l n s k]
  unfold film r m
  ring
end Equation
end Material
end Recovery

end

/-! ## The primitive of the velocity correction -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Equation
open Label Label.Geometry Label.ForceTest Frenet Average Oscillation.Rotor
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {φ ψ : ℝ → ℝ}
  {A₁ : Mark → ℝ} {B : ℝ}

theorem velocity_one (u₁ : Batch ps c C) (J : Projection) (n s k)
    (h : Continuous φ) (l : Periodic φ) :
    (ps n).alpha s*pair φ (frameAt u₁ J n s k).U₁ =
      (test u₁ (moment J) φ n s + scale (k₁ n)^2*test u₁ (tilt J) φ n s)/
        sampleMass (ps n) s^2 := by
  let w := frameAt u₁ J n s k
  let F := film u₁ J n s k
  let r := scale (k₁ n)
  let m := sampleMass (ps n) s
  have p : w.U₁=fun x => (1/m^2)*(F (moment J) x+r^2*F (tilt J) x) := by
    funext x
    change w.u x*w.T x*w.f x/m=(1/m^2)*
      (w.g x*w.f x*(w.u x*w.T x*w.energy x)+r^2*(w.g x*w.f x*(w.u x*w.T x)))
    have y : w.g x*(w.energy x+r^2)=m := w.density x
    have z : 0<m := w.mass
    field_simp
    linear_combination -w.u x*w.T x*w.f x*y
  have b := continuous_const (y:=r^2) |>.mul (film_ct u₁ J n s k (tilt_ct J))
  erw [p,scaled,pair_add h (film_ct u₁ J n s k (moment_ct J)) b,scaled,
    read_test u₁ J (moment_ct J) h l n s k,read_test u₁ J (tilt_ct J) h l n s k]
  unfold film r m
  ring
end Equation
end Material
end Recovery

end

/-! ## The exact finite-frequency weak velocity -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Equation
open Label Label.Geometry Label.ForceTest Frenet Average Oscillation.Rotor
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {φ ψ : ℝ → ℝ}
  {A₁ : Mark → ℝ} {B : ℝ}

def signal (u₁ : Batch ps c C) (J : Projection) (φ : ℝ → ℝ) (n : ℕ) (s) :=
  (ps n).alpha s*pair φ (u₁.rate J n ((ps n).phys s))
def bias (u₁ : Batch ps c C) (J : Projection) (φ : ℝ → ℝ) (n : ℕ) (s) :=
  let r := scale (k₁ n)
  let m := sampleMass (ps n) s
  (-(test u₁ (defect J) φ n s + 3*mean*test u₁ (torque J) φ n s +
    r^2*test u₁ (normalMark J) φ n s)/m -
    r*((test u₁ (moment J) (deriv φ) n s + r^2*test u₁ (tilt J) (deriv φ) n s)/m^2))

theorem velocity_identity (u₁ : Batch ps c C) (J : Projection)
    (h : ContDiff ℝ 1 φ) (l : Periodic φ) (n s k) :
    signal u₁ J φ n s =
      (ps n).alpha s*pair φ (transport (frameAt u₁ J n s k))+bias u₁ J φ n s := by
  have e : u₁.rate J n ((ps n).phys s)=(frameAt u₁ J n s k).speed :=
    funext fun y => ((lane (ps n) J _).velocity
      ((u₁.annulus n).bounds (u₁.small n) ((ps n).within k)) ((path (u₁.smooth n)).offset _) y).symm
  have i : Periodic (deriv φ) := actual_deriv_periodic l (h.differentiable (by decide))
  rw [signal,e,velocity_parts _ h l,mul_sub,mul_add,mul_left_comm _ (scale _),
    velocity_zero u₁ J n s k h.continuous l,velocity_one u₁ J n s k (h.continuous_deriv le_rfl) i]
  unfold bias
  ring
end Equation
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.scaled
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.separate
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.loop_parts
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.bdry
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.cq₀
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.transport_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.velocity_parts
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.film_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.velocity_zero
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.velocity_one
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.velocity_identity
