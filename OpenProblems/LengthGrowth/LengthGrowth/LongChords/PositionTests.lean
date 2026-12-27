import LengthGrowth.LongChords.EffectiveForce

/-! # Centered tests depending on the moving position -/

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

open Dissipation
variable {J : Projection} {Y : ℝ → ℝ → ℝ} {ν : ℝ → Field → ℝ}
  {Q : ℝ → Field} {Z : ℕ → ℝ → Field}

theorem center_joint {ι : Type} [TopologicalSpace ι] {H : ι → ℝ → ℝ}
    (h : ContDiff ℝ 1 φ) (a : Continuous (Function.uncurry H)) :
    Continuous (fun p : ι × ℝ => center φ (H p.1) p.2) := by
  let F (p : ι) (y) := deriv φ y*H p y
  have j : Continuous (Function.uncurry F) := ((h.continuous_deriv le_rfl).comp continuous_snd).mul a
  have b : Continuous (fun p : ι × ℝ => prim (F p.1) p.2) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f:=fun p : ι × ℝ => F p.1)
      (j.comp (continuous_fst.fst.prodMk continuous_snd)) continuous_snd
  have u : Continuous (fun p => pair (deriv φ) (H p)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' j _ _
  have v : Continuous (Function.uncurry (fun p => potential φ (H p))) :=
    (b.sub (continuous_snd.mul (u.comp continuous_fst))).sub ((h.continuous.comp continuous_snd).mul a)
  have l : Continuous (fun p => total (potential φ (H p))) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' v _ _
  exact v.sub (l.comp continuous_fst)

def operator (φ : ℝ → ℝ) (Q : Field) : Field := field (center φ (extendField Q))

theorem operator_ct (h : ContDiff ℝ 1 φ) : Continuous (operator φ) := by
  have a : Continuous (Function.uncurry extendField) :=
    continuous_fst.eval ((trim_ct.comp continuous_snd).subtype_mk (fun _ => trim_mem _))
  have e := center_joint h a
  apply ContinuousMap.continuous_of_continuous_uncurry
  have b : Continuous (fun p : Field × Icc (0:ℝ) 1 => center φ (extendField p.1) p.2) :=
    e.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  exact b.congr (fun p => (field_eq (center_ct h (extend_ct p.1)).continuousOn p.2).symm)

theorem operator_eq (h : ContDiff ℝ 1 φ) (a : Continuous X) :
    operator φ (field X)=field (center φ X) := by
  let v := extendField (field X)
  have i : Continuous v := extend_ct _
  have b : pair (deriv φ) v=pair (deriv φ) X := by
    apply intervalIntegral.integral_congr
    intro x k
    rw [uIcc_of_le zero_le_one] at k
    exact congrArg (deriv φ x*·) (extend_field a.continuousOn k)
  have r (x) (k : x∈Icc (0:ℝ) 1) : potential φ v x=potential φ X x := by
    rw [potential,potential,b,show v x=X x from extend_field a.continuousOn k]
    congr 2
    apply intervalIntegral.integral_congr
    intro y l
    rw [uIcc_of_le k.1] at l
    exact congrArg (deriv φ y*·) (extend_field a.continuousOn ⟨l.1,l.2.trans k.2⟩)
  have u : total (potential φ v)=total (potential φ X) := by
    apply intervalIntegral.integral_congr
    intro x k
    rw [uIcc_of_le zero_le_one] at k
    exact r x k
  ext x
  change field (center φ v) x=_
  rw [field_eq (center_ct h i).continuousOn,field_eq (center_ct h a).continuousOn,
    center,center,u,r _ x.property]
end Equation
end Material
end Recovery

end

/-! ## Uniform size of centered tests -/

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

open Dissipation
variable {J : Projection} {Y : ℝ → ℝ → ℝ} {ν : ℝ → Field → ℝ}
  {Q : ℝ → Field} {Z : ℕ → ℝ → Field}

theorem int_cap (i : x∈Icc (0:ℝ) 1) (h : 0≤B) (k : ∀ y∈Icc (0:ℝ) 1,|f y|≤B) :
    |prim f x|≤B := by
  rw [prim,←Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C:=B) ?_).trans
  · rw [sub_zero,abs_of_nonneg i.1]
    simpa using mul_le_mul_of_nonneg_left i.2 h
  intro y j
  rw [uIoc_of_le i.1] at j
  rw [Real.norm_eq_abs]
  exact k y ⟨j.1.le,j.2.trans i.2⟩

theorem center_bound (a : 0≤A) (b : 0≤B) (v : 0≤D)
    (p : ∀ x∈Icc (0:ℝ) 1,|φ x|≤A) (q : ∀ x∈Icc (0:ℝ) 1,|deriv φ x|≤B)
    (d : ∀ x∈Icc (0:ℝ) 1,|X x|≤D) (i : x∈Icc (0:ℝ) 1) :
    |center φ X x|≤2*(B*D+B*D+A*D) := by
  have e (x) (l : x∈Icc (0:ℝ) 1) : |prim (fun t => deriv φ t*X t) x|≤B*D :=
    int_cap l (by positivity) fun y j => by
      rw [abs_mul];exact mul_le_mul (q y j) (d y j) (abs_nonneg _) b
  have k : |pair (deriv φ) X|≤B*D := e 1 (right_mem_Icc.mpr zero_le_one)
  have u (x) (l : x∈Icc (0:ℝ) 1) : |potential φ X x|≤B*D+B*D+A*D := by
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (e x l) ?_)) ?_)
    · rw [abs_mul,abs_of_nonneg l.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) l.2).trans k
    rw [abs_mul]
    exact mul_le_mul (p x l) (d x l) (abs_nonneg _) a
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add (u x i)
    (int_cap (right_mem_Icc.mpr zero_le_one) (by positivity) u))
end Equation
end Material
end Recovery

end

/-! ## Testing with the positions of the actual flows -/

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

open Dissipation
variable {J : Projection} {Y : ℝ → ℝ → ℝ} {ν : ℝ → Field → ℝ}
  {Q : ℝ → Field} {Z : ℕ → ℝ → Field}

def probeField (u₁ : Batch ps c C) (J : Projection) (φ : ℝ → ℝ) (n : ℕ) (t) :=
  field (probe u₁ J φ n t)
def targetField (Y : ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (t : ℝ) :=
  operator φ (field (Y t))

theorem position_slice (u₁ : Batch ps c C) (J : Projection) (n) (i : t∈Icc 0 1) :
    Continuous (values ps (u₁.pos J) n t) :=
  (frame_position u₁ J n t i) ▸ position_ct (frameAt u₁ J n t i)

theorem probe_bound (u₁ : Batch ps c C) (J : Projection) (h : ContDiff ℝ 1 φ) (l : Periodic φ) :
    ∃ B : ℝ,0≤B ∧ ∀ n,∀ t∈Icc 0 1,∀ x,|probe u₁ J φ n t x|≤B := by
  obtain ⟨K,e,j⟩ := phi_bound h.continuous l
  have v : Periodic (deriv φ) := actual_deriv_periodic l (h.differentiable (by decide))
  obtain ⟨L,d,q⟩ := phi_bound (h.continuous_deriv le_rfl) v
  let A := |3*C+speedLimit T M C (1/2)|
  have y : 0≤A := abs_nonneg _
  refine ⟨2*(L*A+L*A+K*A),by positivity,?_⟩
  intro n t i x
  have b (x) (_ : x∈Icc (0:ℝ) 1) : |values ps (u₁.pos J) n t x|≤A :=
    ((u₁.co J n).bound u₁.enough i x).trans (le_abs_self _)
  have r := (probe_loop u₁ J h l n i).sub_zsmul_eq (x:=x) ⌊x⌋
  have z : probe u₁ J φ n t (Int.fract x)=probe u₁ J φ n t x := by
    simpa only [Int.fract,zsmul_eq_mul,mul_one] using r
  rw [←z]
  exact center_bound (zero_le_one.trans e) (zero_le_one.trans d) y (fun x _ => j x)
    (fun x _ => q x) b ⟨Int.fract_nonneg x,(Int.fract_lt_one x).le⟩

theorem target_ct (i : Converge ps (u₁.pos J) C Y) (h : ContDiff ℝ 1 φ) :
    Continuous (fun t => targetField Y φ (trim t)) := by
  have v : ContinuousOn (Function.uncurry Y) (Icc 0 1 ×ˢ Icc 0 1) :=
    i.1.mono fun _ l => ⟨l.1,l.2.1,l.2.2.trans (by norm_num)⟩
  exact (operator_ct h).comp (field_ct v)

theorem probe_converges (i : Converge ps (u₁.pos J) C Y) (h : ContDiff ℝ 1 φ)
    (k : t∈Icc 0 1) :
    Tendsto (fun n => probeField u₁ J φ n t) atTop (𝓝 (targetField Y φ t)) := by
  have b : TendstoUniformlyOn (fun n => values ps (u₁.pos J) n t) (Y t) atTop (Icc 0 1) := by
    refine Metric.tendstoUniformlyOn_iff.mpr ?_
    intro ε e
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp i.2.1 ε e] with n m
    exact fun x l => m (t,x) ⟨k,l.1,l.2.trans (by norm_num)⟩
  have r := field_convergence (fun n => (position_slice u₁ J n k).continuousOn) b
  apply (((operator_ct h).tendsto _).comp r).congr'
  exact Eventually.of_forall fun n => operator_eq h (position_slice u₁ J n k)
end Equation
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.center_joint
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.operator_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.operator_eq
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.int_cap
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.center_bound
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.position_slice
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.probe_bound
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.target_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.probe_converges
