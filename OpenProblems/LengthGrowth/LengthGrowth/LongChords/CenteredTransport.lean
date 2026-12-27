import LengthGrowth.LongChords.VelocityCorrections

/-! # Centered spatial tests of the finite transport equation -/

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

def potential (φ X : ℝ → ℝ) (x : ℝ) :=
  prim (fun y => deriv φ y*X y) x-x*pair (deriv φ) X-φ x*X x
def center (φ X : ℝ → ℝ) (x : ℝ) := potential φ X x-total (potential φ X)

theorem potential_ct (h : ContDiff ℝ 1 φ) (a : Continuous X) : Continuous (potential φ X) :=
  ((prim_cont ((h.continuous_deriv le_rfl).mul a)).sub (continuous_id.mul continuous_const)).sub
    (h.continuous.mul a)

theorem center_ct (h : ContDiff ℝ 1 φ) (a : Continuous X) : Continuous (center φ X) :=
  (potential_ct h a).sub continuous_const

theorem center_loop (h : ContDiff ℝ 1 φ) (l : Periodic φ) (a : Continuous X) (p : Periodic X) :
    Periodic (center φ X) := by
  have j : Periodic (deriv φ) := actual_deriv_periodic l (h.differentiable (by decide))
  have b : Function.Periodic (fun y => deriv φ y*X y) 1 := fun y => by simp only [j y,p y]
  intro x
  have r := Density.jump (f:=fun y => deriv φ y*X y) ((h.continuous_deriv le_rfl).mul a) b x
  unfold center potential
  rw [r,l x,p x]
  unfold pair prim
  ring

theorem center_zero (h : ContDiff ℝ 1 φ) (a : Continuous X) : total (center φ X)=0 := by
  have e := potential_ct h a
  unfold total center
  rw [intervalIntegral.integral_sub (e.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const]
  simp [total]

theorem center_deriv (h : ContDiff ℝ 1 φ) (w : Axis c K ε m) (x) :
    HasDerivAt (center φ w.X) (-pair (deriv φ) w.X-φ x*w.tangent x) x := by
  have a : Continuous w.X := continuous_iff_continuousAt.mpr fun x => (w.dx x).continuousAt
  have d := prime (f:=fun y => deriv φ y*w.X y) ((h.continuous_deriv le_rfl).mul a) x
  refine ((((d.sub ((hasDerivAt_id' x).mul_const _)).sub
    (((h.differentiable (by decide) x).hasDerivAt).mul (w.dx x))).sub_const _).congr_deriv ?_)
  unfold Axis.tangent
  ring
end Equation
end Material
end Recovery

end

/-! ## Testing the tangential velocity by the centered primitive -/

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

theorem position_ct (w : Axis c K ε m) : Continuous w.X :=
  continuous_iff_continuousAt.mpr fun x => (w.dx x).continuousAt

theorem flip (f g) : pair f g=pair g f := by
  apply intervalIntegral.integral_congr
  intro x _
  exact mul_comm _ _

theorem transport_parts (h : ContDiff ℝ 1 φ) (l : Periodic φ)
    (w : Axis c K ε m) (z : total w.q=0) :
    pair φ (transport w)=pair (center φ w.X) (deriv w.q) := by
  let a := -pair (deriv φ) w.X
  let Y (x) := φ x*w.tangent x
  have j : Continuous Y := h.continuous.mul (w.cg.mul w.ct)
  have b : Continuous (fun x => a-Y x) := continuous_const.sub j
  have e := loop_parts (center_ct h (position_ct w)) (cq₀ w) b w.cq
    (center_deriv h w) (fun x => (w.dq x).differentiableAt.hasDerivAt)
    (by rw [bdry (center_loop h l (position_ct w) w.loop),bdry w.pq])
  have r : pair (fun x => a-Y x) w.q= -pair φ (transport w) := by
    rw [flip,separate (cq₀ w) continuous_const j,flip w.q (fun _ => a),pair_const,z,mul_zero,zero_sub]
    congr 1
    apply intervalIntegral.integral_congr
    intro x _
    unfold Y transport
    ring
  rw [e,r,neg_neg]

theorem transport_formula (h : ContDiff ℝ 1 φ) (l : Periodic φ)
    (w : Axis c K ε m) (z : total w.q=0) :
    let Q := center φ w.X
    pair φ (transport w)=
    (pair Q (fun x => w.g x*w.f x^2)-ε*pair Q (weighted w w.u))/m := by
  intro Q
  have a : Continuous Q := center_ct h (position_ct w)
  have e : deriv w.q=fun x => (1/m)*(w.drift x-total w.drift) := by
    funext x
    rw [(w.dq x).deriv]
    unfold Axis.drift
    ring
  have r : w.drift=fun x => w.g x*w.f x^2-ε*weighted w w.u x := by
    funext x
    unfold Axis.drift forcing weighted
    ring
  rw [transport_parts h l w z,e,scaled,separate a w.continuous_drift continuous_const,
    flip Q (fun _ => total w.drift),pair_const,show total Q=0 from center_zero h (position_ct w),
    mul_zero,sub_zero,r]
  erw [separate a w.continuous_cost ((continuous_const (y:=ε)).mul (weighted_ct w w.cu)),scaled]
  ring
end Equation
end Material
end Recovery

end

/-! ## Finite transport and force in terms of the same loss -/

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

theorem frame_position (u₁ : Batch ps c C) (J : Projection) (n s k) :
    (frameAt u₁ J n s k).X=values ps (u₁.pos J) n s :=
  ((continued (evolution (u₁.smooth n) J)).2 _ ((ps n).within k).1).symm

theorem drift_zero (u₁ : Batch ps c C) (J : Projection) (n s k) :
    total (frameAt u₁ J n s k).q=0 :=
  ((lane (ps n) J _).integrals ((u₁.annulus n).bounds (u₁.small n)
    ((ps n).within k)) ((path (u₁.smooth n)).offset _)).2

def probe (u₁ : Batch ps c C) (J : Projection) (φ : ℝ → ℝ) (n : ℕ) (s) :=
  center φ (values ps (u₁.pos J) n s)

theorem probe_ct (u₁ : Batch ps c C) (J : Projection)
    (h : ContDiff ℝ 1 φ) (n) (k : s∈Icc 0 1) : Continuous (probe u₁ J φ n s) := by
  rw [probe,←frame_position u₁ J n s k]
  exact center_ct h (position_ct _)

theorem probe_loop (u₁ : Batch ps c C) (J : Projection)
    (h : ContDiff ℝ 1 φ) (l : Periodic φ) (n) (k : s∈Icc 0 1) : Periodic (probe u₁ J φ n s) := by
  rw [probe,←frame_position u₁ J n s k]
  exact center_loop h l (position_ct _) (Axis.loop _)

theorem finite_loss (u₁ : Batch ps c C) (J : Projection) (ψ : ℝ → ℝ) (n s k) :
    expenditure u₁ ψ n s=(ps n).alpha s*pair ψ (fun x =>
      (frameAt u₁ J n s k).g x*(frameAt u₁ J n s k).f x^2) := by
  let F (s) (k : s∈Icc 0 1) := pair ψ (fun x =>
    (frameAt u₁ J n s k).g x*(frameAt u₁ J n s k).f x^2)
  have e (t) (i : t∈Icc 0 1) (p : t=s) : F t i=F s k := by subst t;rfl
  change F (trim s) (trim_mem s)*(ps n).alpha (trim s)=(ps n).alpha s*F s k
  rw [e _ _ (trim_eq k),trim_eq k,mul_comm]

theorem finite_equation (u₁ : Batch ps c C) (J : Projection)
    (h : ContDiff ℝ 1 φ) (l : Periodic φ) (n) (k : s∈Icc 0 1) :
    signal u₁ J φ n s =
    (expenditure u₁ (probe u₁ J φ n s) n s -
      scale (k₁ n)*test u₁ Prod.fst (probe u₁ J φ n s) n s)/sampleMass (ps n) s+
        bias u₁ J φ n s := by
  rw [velocity_identity u₁ J h l n s k,transport_formula h l _ (drift_zero u₁ J n s k),
    finite_loss u₁ J _ n s k,
    read_test u₁ J continuous_fst (probe_ct u₁ J h n k) (probe_loop u₁ J h l n k) n s k]
  let w := frameAt u₁ J n s k
  have e : Prod.fst ∘ stamped u₁ n s=w.u := rfl
  simp only [e,probe,frame_position u₁ J n s k]
  unfold w
  ring
end Equation
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.potential_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.center_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.center_loop
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.center_zero
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.center_deriv
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.position_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.flip
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.transport_parts
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.transport_formula
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.frame_position
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.drift_zero
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.probe_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.probe_loop
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.finite_loss
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.finite_equation
