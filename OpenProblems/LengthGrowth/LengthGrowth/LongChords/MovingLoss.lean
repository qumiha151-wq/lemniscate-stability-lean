import LengthGrowth.LongChords.PositionTests

/-! # Passage to the same loss under moving position tests -/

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

theorem real_position (u₁ : Batch ps c C) (J : Projection) (n) :
    Continuous (Function.uncurry (u₁.pos J n)) :=
  (continued (evolution (u₁.smooth n) J)).1.joint

def correction (u₁ : Batch ps c C) (J : Projection) (φ : ℝ → ℝ) (n t) :=
  test u₁ Prod.fst (probe u₁ J φ n t) n t

theorem correction_ct (u₁ : Batch ps c C) (J : Projection) (h : ContDiff ℝ 1 φ) (n) :
    ContinuousOn (correction u₁ J φ n) (Icc 0 1) := by
  let a := u₁.smooth n
  let p := ps n
  let G (t x) := (dataAt p t).ρ x*(dataAt p t).f x*
    ((dataAt p t).u x*center φ (u₁.pos J n t) ((path a).forward t x))
  have e := Cubic.joint a first
  have b := center_joint h (real_position u₁ J n)
  have j : Continuous (Function.uncurry G) :=
    (e.cr.mul e.cf).mul (e.cu.mul (b.comp (continuous_fst.prodMk e.cy)))
  have l : Continuous (fun t => prim (G t) p.shape.period) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' j _ _
  exact p.alpha_ct.mul (l.comp_continuousOn p.lipschitz.1.continuousOn)

theorem correction_limit (u₁ : Batch ps c C) (J : Projection) (h : ContDiff ℝ 1 φ)
    (l : Periodic φ) :
    Transfer (fun n t => scale (k₁ n)*correction u₁ J φ n t) (fun _ => 0) := by
  apply negl_mul (G:=eps k₁) (fun n =>
    ((correction_ct u₁ J h n).intervalIntegrable_of_Icc zero_le_one).1) _ (epsilon_limit u₁)
  obtain ⟨K,e,j⟩ := mark_bound (A:=Prod.fst) continuous_fst c M
  obtain ⟨B,b,g⟩ := probe_bound u₁ J h l
  have r := normK_pos T M
  refine ⟨normK T M*(K*B),by positivity,fun n t i => ?_⟩
  have m (x) (k : x∈box c M) (y) : |x.1*probe u₁ J φ n t y|≤K*B := by
    rw [abs_mul]
    exact mul_le_mul (j _ k) (g n t i y) (abs_nonneg _) (by linarith)
  exact (test_bound u₁ continuous_fst (probe_ct u₁ J h n i) (by positivity) m n i).trans
    (mul_le_mul_of_nonneg_right (norm_le _ _) (by positivity))
end Equation
end Material
end Recovery

end

/-! ## Time-dependent continuous fields for the same loss distribution -/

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

theorem fixed_loss (d : Distribution u₁ τ m₁ ν) (Q : Field) :
    Passage (fun n t => acting u₁ n t Q) (fun t => ν t Q) := by
  have r : field (extendField Q)=Q := by
    ext x
    exact (field_eq (extend_ct Q).continuousOn x).trans (extend_eq Q x.property)
  have k := d.localize (extendField Q) (extend_ct Q)
  rw [r] at k
  exact ⟨fun n => ((acting_ct u₁ n Q).intervalIntegrable 0 1).1,k.1,k.2⟩

theorem moving_loss (d : Distribution u₁ τ m₁ ν)
    (a : ∀ n,Integrable (fun t => acting u₁ n t (Z n t)) clockVol)
    (h : ∀ n,∀ t∈Icc 0 1,‖Z n t‖≤B) (b : 0≤B)
    (r : Continuous (fun x => Q (trim x)))
    (u : ∀ t∈Icc 0 1,Tendsto (fun n => Z n t) atTop (𝓝 (Q t))) :
    Transfer (fun n t => acting u₁ n t (Z n t)) (fun t => ν t (Q t)) := by
  have k := (ps 0).span_pos.le.trans (ps 0).span_up
  have v (n t) (x : Field) (m : ‖x‖≤B) : |acting u₁ n t x|≤(T+M^2)*B :=
    ((acting_positive u₁ n t).bound _).trans (mul_le_mul_of_nonneg_left m k)
  have p (n t) (i : t∈Icc 0 1) := v n t _ (h n t i)
  have e (x) : ‖Q (trim x)‖≤B :=
    le_of_tendsto' (u _ (trim_mem x)).norm (fun n => h n _ (trim_mem x))
  have f (t) (i : t∈Icc 0 1) (x : ℕ → ℝ) (l : Tendsto x atTop (𝓝 t)) :
      Tendsto (fun n => Q (trim (x n))) atTop (𝓝 (Q t)) := by
    simpa only [Function.comp_def,trim_eq i] using (r.tendsto _).comp l
  refine ⟨Passage.adapt (fun x => fixed_loss d (Q (trim x)))
    (fun x n t _ => v n t _ (e x)) a p ?_ ?_,⟨_,mul_nonneg k b,p⟩⟩
  · intro t i x l
    exact ((d.positive t).ct.tendsto _).comp (f t i x l)
  intro j y t i x l
  have z := (((u t i).comp y).dist (f t i x l)).const_mul (T+M^2)
  rw [dist_self,mul_zero] at z
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero (fun _ => abs_nonneg _) _ z
  intro n
  rw [←Real.dist_eq]
  exact (acting_positive u₁ _ _).lip _ _
end Equation
end Material
end Recovery

end

/-! ## Convergence of the loss against the centered position tests -/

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

def testedLoss (u₁ : Batch ps c C) (J : Projection) (φ : ℝ → ℝ) (n t) :=
  expenditure u₁ (probe u₁ J φ n t) n t

theorem tested_ct (u₁ : Batch ps c C) (J : Projection) (h : ContDiff ℝ 1 φ) (n) :
    ContinuousOn (testedLoss u₁ J φ n) (Icc 0 1) := by
  let w := movingFrame u₁ first n
  let G (t x) := probe u₁ J φ n (trim t) x*((w t).g x*(w t).f x^2)
  have v : Continuous (fun t => (ps n).phys (trim t)) :=
    (ps n).lipschitz.1.continuousOn.comp_continuous trim_ct trim_mem
  have e := center_joint h (real_position u₁ J n)
  have y : Continuous (Function.uncurry G) :=
    (e.comp ((v.comp continuous_fst).prodMk continuous_snd)).mul
      ((moving_g_ct u₁ first n).mul ((moving_f_ct u₁ first n).pow 2))
  have j : Continuous (fun t => total (G t)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' y _ _
  refine (j.mul (weights_ct ps n)).continuousOn.congr ?_
  intro t i
  change expenditure u₁ (probe u₁ J φ n t) n t=expenditure u₁ (probe u₁ J φ n (trim t)) n t
  rw [trim_eq i]

theorem probe_limit (i : Converge ps (u₁.pos J) C Y)
    (d : Distribution u₁ τ m₁ ν) (h : ContDiff ℝ 1 φ) (l : Periodic φ) :
    Transfer (testedLoss u₁ J φ) (fun t => ν t (targetField Y φ t)) := by
  obtain ⟨B,b,r⟩ := probe_bound u₁ J h l
  have e (n t) (k : t∈Icc 0 1) :
      acting u₁ n t (probeField u₁ J φ n t)=testedLoss u₁ J φ n t :=
    acting_field _ _ _ (probe_ct u₁ J h n k)
  have u (n) : Integrable (fun t => acting u₁ n t (probeField u₁ J φ n t)) clockVol :=
    ((tested_ct u₁ J h n).intervalIntegrable_of_Icc zero_le_one).1.congr
      (on_clock.mono fun t k => (e n t k).symm)
  have a (n t) (k : t∈Icc 0 1) : ‖probeField u₁ J φ n t‖≤B := by
    apply ((probeField u₁ J φ n t).norm_le b).mpr
    intro x
    rw [Real.norm_eq_abs,probeField,field_eq (probe_ct u₁ J h n k).continuousOn]
    exact r n t k _
  exact (moving_loss d u a b (target_ct i h)
    (fun _ => probe_converges i h)).congr e EventuallyEq.rfl
end Equation
end Material
end Recovery

end

/-! ## The transport and force terms in the limiting velocity -/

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

variable {U : ℝ → ℝ → ℝ}
def advection (m₁ : ℝ → ℝ) (ν : ℝ → Field → ℝ) (Y : ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (t) :=
  ν t (targetField Y φ t)/m₁ t

def velocityLimit (m₁ τ : ℝ → ℝ) (ν : ℝ → Field → ℝ)
    (Y₁ Y₂ Y U : ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (t) :=
  advection m₁ ν Y φ t + residualWork m₁ τ Y₁ Y₂ U φ t

theorem velocity_limit (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (d : Distribution u₁ τ m₁ ν)
    (i : Converge ps (u₁.pos J) C Y)
    (j : AxisChoice J U (limit1 m₁ Y₁ Y₂) (limit2 m₁ Y₁ Y₂))
    (h : ContDiff ℝ 1 φ) (l : Periodic φ) :
    Transfer (signal u₁ J φ) (velocityLimit m₁ τ ν Y₁ Y₂ Y U φ) := by
  have a := ((probe_limit i d h l).sub (correction_limit u₁ J h l)).multiply (inverse_limit v₁)
  apply (a.add (bias_limit v₁ h l j)).congr
  · intro n t k
    rw [finite_equation u₁ J h l n k]
    unfold testedLoss correction invMass
    ring
  exact Eventually.of_forall fun t => by unfold velocityLimit advection;ring
end Equation
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.real_position
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.correction_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.correction_limit
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.fixed_loss
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.moving_loss
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.tested_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.probe_limit
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.velocity_limit
