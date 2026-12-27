import LengthGrowth.LongChords.MovingLoss

/-! # Position increments at every clock time for both coordinates -/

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

theorem clock_primitive (p : Flow T K M) (h : Continuous f) (k : s∈Icc 0 1) :
    prim (fun t => p.alpha t*f (p.phys t)) s=prim f (p.phys s) := by
  have i : ContinuousOn p.phys (Icc 0 s) := p.lipschitz.1.continuousOn.mono (Icc_subset_Icc_right k.2)
  have e : ContinuousOn (fun t => p.alpha t*f (p.phys t)) (Icc 0 s) :=
    (p.alpha_ct.mono (Icc_subset_Icc_right k.2)).mul (h.comp_continuousOn i)
  have y := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le k.1
    ((prim_cont h).comp_continuousOn i) (f':=fun t => p.alpha t*f (p.phys t))
    (fun t v => ((prime h (p.phys t)).comp t (p.derivative ⟨v.1,v.2.trans_le k.2⟩)).congr_deriv
      (mul_comm _ _)) (e.intervalIntegrable_of_Icc k.1 (μ:=volume))
  simp only [Function.comp_apply,p.initial,show prim f 0=0 by simp [prim],sub_zero] at y
  exact y

theorem finite_primitive (u₁ : Batch ps c C) (J : Projection) (h : Continuous φ)
    (n) (k : s∈Icc 0 1) :
    prim (signal u₁ J φ n) s =
      pair φ (values ps (u₁.pos J) n s)-pair φ (values ps (u₁.pos J) n 0) := by
  let p := ps n
  let F (t x) := φ x*u₁.pos J n t x
  let G (t x) := φ x*u₁.rate J n t x
  have v := (continued (evolution (u₁.smooth n) J)).1
  have i : Continuous (Function.uncurry F) := (h.comp continuous_snd).mul v.joint
  have l : Continuous (Function.uncurry G) := (h.comp continuous_snd).mul v.jointU
  have m : Continuous (fun t => prim (G t) 1) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' l _ _
  have r := Cubic.rectangle i l (fun t _ x => (v.material t (mem_univ _) x).const_mul (φ x))
    zero_le_one le_rfl (p.within k).1
  change prim (fun t => p.alpha t*prim (G (p.phys t)) 1) s=
    prim (F (p.phys s)) 1-prim (F (p.phys 0)) 1
  rw [clock_primitive p m k,p.initial]
  exact r

theorem Passage.primitive {F : ℕ → ℝ → ℝ} (a : Passage F f) (k : s∈Icc 0 1) :
    Tendsto (fun n => prim (F n) s) atTop (𝓝 (prim f s)) := by
  have e := a.sets (Ioc 0 s) measurableSet_Ioc
  have r : clockVol.restrict (Ioc 0 s)=volume.restrict (Ioc 0 s) :=
    Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_right k.2)
  simp only [prim,intervalIntegral.integral_of_le k.1,←r]
  exact e
end Equation
end Material
end Recovery

end

/-! ## The weak equation for the limiting curve at every clock time -/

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

theorem slice_ct (i : Converge ps (u₁.pos J) C Y) (k : t∈Icc 0 1) :
    ContinuousOn (Y t) (Icc 0 1) :=
  i.1.comp (continuousOn_const.prodMk continuousOn_id)
    (fun _ l => ⟨k,l.1,l.2.trans (by norm_num)⟩)

theorem position_pair (i : Converge ps (u₁.pos J) C Y) (k : t∈Icc 0 1) (h : Continuous φ) :
    Tendsto (fun n => pair φ (values ps (u₁.pos J) n t)) atTop (𝓝 (pair φ (Y t))) := by
  let v := extendField (field (Y t))
  have a : Slow (fun n => values ps (u₁.pos J) n t) v := by
    refine ⟨fun n => position_slice u₁ J n k,extend_ct _,Metric.tendstoUniformlyOn_iff.mpr ?_⟩
    intro ε e
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp i.2.1 ε e] with n p
    intro x j
    rw [show v x=Y t x from extend_field (slice_ct i k) j]
    exact p (t,x) ⟨k,j.1,j.2.trans (by norm_num)⟩
  have e : pair φ v=pair φ (Y t) := by
    apply intervalIntegral.integral_congr
    intro x j
    rw [uIcc_of_le zero_le_one] at j
    exact congrArg (φ x*·) (extend_field (slice_ct i k) j)
  rw [←e]
  exact a.law.test (fixed h)

def EquationOn (m₁ τ : ℝ → ℝ) (ν : ℝ → Field → ℝ)
    (Y₁ Y₂ Y U : ℝ → ℝ → ℝ) : Prop :=
  ∀ φ : ℝ → ℝ,ContDiff ℝ 1 φ → Periodic φ →
    Integrable (advection m₁ ν Y φ) clockVol ∧
    Integrable (residualWork m₁ τ Y₁ Y₂ U φ) clockVol ∧
    ∀ s∈Icc (0:ℝ) 1,pair φ (Y s)-pair φ (Y 0)=prim (velocityLimit m₁ τ ν Y₁ Y₂ Y U φ) s

theorem weak_equation {U : ℝ → ℝ → ℝ}
    (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (d : Distribution u₁ τ m₁ ν)
    (i : Converge ps (u₁.pos J) C Y)
    (j : AxisChoice J U (limit1 m₁ Y₁ Y₂) (limit2 m₁ Y₁ Y₂)) :
    EquationOn m₁ τ ν Y₁ Y₂ Y U := by
  intro φ h l
  have r := velocity_limit v₁ d i j h l
  have f := (bias_limit v₁ h l j).output
  refine ⟨(r.output.sub f).congr ?_,f,fun s k => ?_⟩
  · exact Eventually.of_forall fun t => add_sub_cancel_right _ _
  apply tendsto_nhds_unique _ (r.primitive k)
  have a := (position_pair i k h.continuous).sub
    (position_pair i (left_mem_Icc.mpr zero_le_one) h.continuous)
  exact a.congr' (Eventually.of_forall fun n => (finite_primitive u₁ J h.continuous n k).symm)

theorem motion (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (d : Distribution u₁ τ m₁ ν) :
    EquationOn m₁ τ ν Y₁ Y₂ Y₁ (limit1 m₁ Y₁ Y₂) ∧
    EquationOn m₁ τ ν Y₁ Y₂ Y₂ (limit2 m₁ Y₁ Y₂) :=
  ⟨weak_equation v₁ d v₁.one (.inl ⟨rfl,rfl⟩),
    weak_equation v₁ d v₁.two (.inr ⟨rfl,rfl⟩)⟩
end Equation
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.clock_primitive
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.finite_primitive
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.Passage.primitive
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.slice_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.position_pair
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.weak_equation
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.motion
