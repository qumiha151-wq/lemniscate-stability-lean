import LengthGrowth.LongChords.PeriodicPosition

/-! # Transport on integrable spatial densities -/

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

namespace Balance
open Label Label.Geometry Dissipation Average Equation
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ Y U : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {φ ψ : ℝ → ℝ}
  {J : Projection} {ν : ℝ → Field → ℝ} {B α : ℝ} {Q : Field} {L₁ : Field → ℝ}

def charge (L₁ : Field → ℝ) (f : ℝ → ℝ) := L₁ (field f)-L₁ 1*total f
def potentialOf (f : ℝ → ℝ) (x) := x*total f-prim f x
def flux (L₁ : Field → ℝ) (f : ℝ → ℝ) := charge L₁ (potentialOf f)

theorem charge_sub (p : Positive B L₁) (a : ContinuousOn f (Icc 0 1))
    (b : ContinuousOn g (Icc 0 1)) :
    charge L₁ (fun x => f x-g x)=charge L₁ f-charge L₁ g := by
  have e : field (fun x => f x-g x)=field f-field g := by
    ext x
    erw [field_eq (a.sub b),ContinuousMap.sub_apply,field_eq a,field_eq b]
    rfl
  unfold charge total
  rw [e,p.sub,intervalIntegral.integral_sub (a.intervalIntegrable_of_Icc zero_le_one)
    (b.intervalIntegrable_of_Icc zero_le_one)]
  ring

theorem charge_add (p : Positive B L₁) (a : ContinuousOn f (Icc 0 1))
    (b : ContinuousOn g (Icc 0 1)) :
    charge L₁ (fun x => f x+g x)=charge L₁ f+charge L₁ g := by
  have e : field (fun x => f x+g x)=field f+field g := by
    ext x
    erw [field_eq (a.add b),ContinuousMap.add_apply,field_eq a,field_eq b]
    rfl
  unfold charge total
  rw [e,p.add,intervalIntegral.integral_add (a.intervalIntegrable_of_Icc zero_le_one)
    (b.intervalIntegrable_of_Icc zero_le_one)]
  ring

theorem charge_mul (p : Positive B L₁) (a : ContinuousOn f (Icc 0 1)) (r : ℝ) :
    charge L₁ (fun x => r*f x)=r*charge L₁ f := by
  have e : field (fun x => r*f x)=r • field f := by
    ext x
    rw [field_eq (show ContinuousOn (fun x => r*f x) (Icc 0 1) from continuousOn_const.mul a),
      ContinuousMap.smul_apply,field_eq a,smul_eq_mul]
  unfold charge total
  rw [e,p.scale,intervalIntegral.integral_const_mul]
  ring

theorem charge_const (p : Positive B L₁) (r : ℝ) : charge L₁ (fun _ => r)=0 := by
  have e : field (fun _ => r)=r • (1:Field) := by
    ext x
    rw [field_eq continuousOn_const,ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.one_apply,mul_one]
  rw [charge,e,p.scale,total,intervalIntegral.integral_const]
  simp only [sub_zero,one_smul,mul_comm r,sub_self]

theorem charge_congr (a : ContinuousOn f (Icc 0 1)) (b : ContinuousOn g (Icc 0 1))
    (e : EqOn f g (Icc 0 1)) : charge L₁ f=charge L₁ g := by
  have k : field f=field g := by
    ext x
    rw [field_eq a,field_eq b,e x.property]
  have y : total f=total g := by
    apply intervalIntegral.integral_congr
    rwa [uIcc_of_le zero_le_one]
  rw [charge,charge,k,y]

theorem charge_bound (p : Positive B L₁) (b : 0≤B) (a : ContinuousOn f (Icc 0 1))
    (k : 0≤K) (v : ∀ x∈Icc (0:ℝ) 1,|f x|≤K) :
    |charge L₁ f|≤2*B*K := by
  have i : ‖field f‖≤K := ((field f).norm_le k).mpr fun x => by
    rw [Real.norm_eq_abs,field_eq a]
    exact v _ x.property
  have d : |L₁ 1|≤B := by simpa using p.bound 1
  have u : |total f|≤K := int_cap (right_mem_Icc.mpr zero_le_one) k v
  rw [two_mul,add_mul]
  exact (abs_sub _ _).trans (add_le_add ((p.bound _).trans (mul_le_mul_of_nonneg_left i b))
    ((abs_mul _ _).trans_le (mul_le_mul d u (abs_nonneg _) b)))
end Balance
end Material
end Recovery

end

/-! ## The zero-mean transport functional on integrable spatial densities -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Balance
open Label Label.Geometry Dissipation Average Equation
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ Y U : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {φ ψ : ℝ → ℝ}
  {J : Projection} {ν : ℝ → Field → ℝ} {B α : ℝ} {Q : Field} {L₁ : Field → ℝ}

theorem pot_ct (a : IntervalIntegrable f volume 0 1) :
    ContinuousOn (potentialOf f) (Icc 0 1) := by
  have c := intervalIntegral.continuousOn_primitive_interval ((intervalIntegrable_iff' (by finiteness)).mp a)
  rw [uIcc_of_le zero_le_one] at c
  exact (continuousOn_id.mul continuousOn_const).sub c

theorem short_prim (a : IntervalIntegrable f volume 0 1) (i : x∈Icc (0:ℝ) 1) :
    |prim f x|≤norm₁ f :=
  (intervalIntegral.abs_integral_le_integral_abs i.1).trans
    (intervalIntegral.integral_mono_interval le_rfl i.1 i.2
      (Eventually.of_forall fun _ => abs_nonneg _) a.abs)

theorem flux_bound (p : Positive B L₁) (b : 0≤B) (a : IntervalIntegrable f volume 0 1) :
    |flux L₁ f|≤4*B*norm₁ f := by
  rw [show 4*B*norm₁ f=2*B*(norm₁ f+norm₁ f) by ring]
  apply charge_bound p b (pot_ct a) (add_nonneg (norm₁_nonneg _) (norm₁_nonneg _))
  intro x i
  apply (abs_sub _ _).trans (add_le_add _ (short_prim a i))
  rw [abs_mul,abs_of_nonneg i.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) i.2).trans (short_prim a (right_mem_Icc.mpr zero_le_one))

theorem flux_sub (p : Positive B L₁) (a : IntervalIntegrable f volume 0 1)
    (b : IntervalIntegrable g volume 0 1) :
    flux L₁ (fun x => f x-g x)=flux L₁ f-flux L₁ g := by
  rw [flux,flux,flux,←charge_sub p (pot_ct a) (pot_ct b)]
  refine charge_congr (pot_ct (a.sub b)) ((pot_ct a).sub (pot_ct b)) ?_
  intro x i
  have h : uIcc 0 x⊆uIcc (0:ℝ) 1 := by
    rw [uIcc_of_le i.1,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_right i.2
  simp only [potentialOf,total,prim,intervalIntegral.integral_sub a b,
    intervalIntegral.integral_sub (a.mono_set h) (b.mono_set h)]
  ring

theorem flux_mul (p : Positive B L₁) (a : IntervalIntegrable f volume 0 1) (r : ℝ) :
    flux L₁ (fun x => r*f x)=r*flux L₁ f := by
  rw [flux,flux,←charge_mul p (pot_ct a)]
  refine charge_congr (pot_ct (a.const_mul _)) (continuousOn_const.mul (pot_ct a)) ?_
  intro x _
  simp only [potentialOf,total,prim,intervalIntegral.integral_const_mul]
  ring
end Balance
end Material
end Recovery

end

/-! ## The transport action on the spatial derivative of the Lipschitz curve -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Balance
open Label Label.Geometry Dissipation Average Equation
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ Y U : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {φ ψ : ℝ → ℝ}
  {J : Projection} {ν : ℝ → Field → ℝ} {B α : ℝ} {Q : Field} {L₁ : Field → ℝ}

theorem product_slope (k : LipschitzWith C.toNNReal X) (p : Continuous φ) :
    IntervalIntegrable (fun y => φ y*deriv X y) volume 0 1 :=
  k.lipschitzOnWith.absolutelyContinuousOnInterval.intervalIntegrable_deriv.continuousOn_mul p.continuousOn

theorem to_charge (p : Positive B L₁) (a : Continuous f) :
    L₁ (field (fun y => f y-total f))=charge L₁ f := by
  have e : field (fun y => f y-total f)=field f-(total f) • (1:Field) := by
    ext x
    erw [field_eq (a.sub continuous_const).continuousOn,ContinuousMap.sub_apply,
      ContinuousMap.smul_apply,field_eq a.continuousOn,smul_eq_mul,ContinuousMap.one_apply,mul_one]
    rfl
  rw [e,p.sub,p.scale,charge,mul_comm (total f)]

theorem potential_eq (k : LipschitzWith C.toNNReal X) (p : Periodic X)
    (a : ContDiff ℝ 1 φ) (l : Periodic φ) (x) :
    potential φ X x=potentialOf (fun y => φ y*deriv X y) x-φ 0*X 0 := by
  have e (x) : prim (fun y => φ y*deriv X y) x=
      φ x*X x-φ 0*X 0-prim (fun y => deriv φ y*X y) x :=
    a.contDiffOn.absolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul
      k.lipschitzOnWith.absolutelyContinuousOnInterval
  have z : total (fun y => φ y*deriv X y)= -pair (deriv φ) X := by
    have h := e 1
    rw [bdry l,bdry p,sub_self,zero_sub] at h
    exact h
  rw [potential,potentialOf,z,e]
  unfold prim pair
  ring

theorem field_action (b : Positive B L₁) (k : LipschitzWith C.toNNReal X) (p : Periodic X)
    (a : ContDiff ℝ 1 φ) (l : Periodic φ) :
    L₁ (operator φ (field X))=flux L₁ (fun y => φ y*deriv X y) := by
  rw [operator_eq a k.continuous,show center φ X = (fun y => potential φ X y-total (potential φ X)) from rfl,to_charge b (potential_ct a k.continuous),
    show potential φ X=fun x => potentialOf (fun y => φ y*deriv X y) x-φ 0*X 0 from
      funext (potential_eq k p a l),
    charge_sub b (pot_ct (product_slope k a.continuous)) continuousOn_const,charge_const b,sub_zero]
  rfl

theorem advects (i : Converge ps (u₁.pos J) C Y) (d : Distribution u₁ τ m₁ ν)
    (h : ContDiff ℝ 1 φ) (l : Periodic φ) (k : t∈Icc 0 1) :
    advection m₁ ν Y φ t =
      flux (ν t) (fun x => φ x*deriv (lift Y t) x)/m₁ t := by
  rw [advection,targetField,←lifted_field i k,field_action (d.positive t) (lip i t) (period _ _) h l]
end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.charge_sub
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.charge_add
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.charge_mul
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.charge_const
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.charge_congr
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.charge_bound
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.pot_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.short_prim
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.flux_bound
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.flux_sub
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.flux_mul
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.product_slope
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.to_charge
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.potential_eq
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.field_action
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.advects
