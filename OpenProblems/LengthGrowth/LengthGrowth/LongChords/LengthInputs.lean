import LengthGrowth.LongChords.MarkedSquare

/-! # Oscillator bounds and material coordinates for length recovery -/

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

open Frenet Oscillation.Rotor Planar
variable {R₀ W₁ W₂ A₀ n₀ : ℝ → ℝ} {ρ : ℝ → ℝ}
  {U₁ U₂ F₁ F₂ : ℝ → ℝ → ℝ} {W W₀ : ℝ → (ℝ → ℝ) → ℝ}
  {H : ℝ} {Z₄ : ℝ → Phase.Slice P} {G₀ : Set ℝ}

namespace LengthLimit

def allowance (c C M : ℝ) := max (max C (bound c M)) (152*M^2)
theorem one_le : C≤allowance c C M := le_max_of_le_left (le_max_left _ _)
theorem axis_le : bound c M≤allowance c C M := le_max_of_le_left (le_max_right _ _)

theorem wave (u₁ : Batch ps c C) (n : ℕ) (i : t∈Icc 0 T) :
    ∃ z : Oscillation.Wave ((ps n).size t) (scale (k₁ n)) (allowance c C M) mean
      (u₁.dual first n t) (u₁.dual second n t),
      (∫ x in 0..(ps n).size t,z.F x^2)=(ps n).loss t := by
  let w := initialAxis (u₁.smooth n) (u₁.annulus n) (u₁.small n) ⟨t,i⟩
  let v := axisAt (u₁.smooth n) second (u₁.annulus n) (u₁.small n) i
  have h : w.Aligned v := aligned _ _ _ ((u₁.annulus n).bounds (u₁.small n) i) _
  have e : total w.g=(ps n).size t :=
    span_eq (u₁.smooth n) (u₁.annulus n) (u₁.small n) ⟨t,i⟩
  have l : w.arclengthState.loss=(ps n).loss t :=
    lost (u₁.smooth n) (u₁.annulus n) (u₁.small n) u₁.rotor u₁.upper u₁.inverse ⟨t,i⟩
  have r := u₁.rotor
  have k : C≤allowance c C M := one_le
  have o : Oscillation.Rotor.Bounds (allowance c C M) :=
    ⟨r.basic.trans k,fun s => (r.height s).trans k,fun s => (r.speed s).trans k,
      fun s => (r.avg s).trans k,fun s => (r.primitive s).trans k⟩
  rw [←e,←l]
  exact w.arclengthState.wave o (w.length.trans axis_le) (w.root_inverse (u₁.inverse.trans k))
    w.mass (by rw [w.label_last,w.label_first,zero_add]) w.label_derivative
    w.stress_ct v.stress_ct w.stress_loop v.stress_loop h.radius

theorem slab (u₁ : Batch ps c C) (J : Projection) (i : a∈Ioo 0 T)
    (j : b∈Ioo 0 T) (e : a<b)
    (z : PhysicalPhase ps P K H τ m₁ ρ U₁ U₂ W W₀ Z₄) :
    Limit a b (allowance c C M) (fun n => scale (k₁ n))
      (fun n => (ps n).energy) (fun n => (ps n).loss)
      (effectiveMass P ρ U₁ U₂) (u₁.pos J) (u₁.rate J) (u₁.dual J) := by
  have sub : Icc a b⊆Icc 0 T := Icc_subset_Icc i.1.le j.2.le
  apply Frenet.limits (fun n => (u₁.co J n).realizes i.1.le j.2.le) (u₁.enough.trans one_le)
  refine ⟨?_,u₁.little,(z.convergence i j e).2.1,z.mass_cont.mono (Icc_subset_Ioo i.1 j.2)⟩
  intro n
  exact actual_cost (ps n).flow i.1 (ps n).zoom (u₁.rotor.basic.trans one_le)
    (M:=M) (le_max_right _ _) (fun t k => (ps n).envelope t (sub k))

end LengthLimit

end Balance
end Material
end Recovery

end

/-! ## Bending derivatives on a common full-measure set -/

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

open Frenet Oscillation.Rotor Planar
variable {R₀ W₁ W₂ A₀ n₀ : ℝ → ℝ} {ρ : ℝ → ℝ}
  {U₁ U₂ F₁ F₂ : ℝ → ℝ → ℝ} {W W₀ : ℝ → (ℝ → ℝ) → ℝ}
  {H : ℝ} {Z₄ : ℝ → Phase.Slice P} {G₀ : Set ℝ}

namespace LengthLimit

structure CoordinateMap (P K m : ℝ) (A₀ n₀ X V : ℝ → ℝ) : Prop where
  change : Phase.Pullback.Lift P (jacLower K) A₀ n₀
  dx : Differentiable ℝ X
  dy : Differentiable ℝ V
  cx : Continuous (deriv X)
  cy : Continuous (deriv V)
  px : Function.Periodic (deriv X) P
  py : Function.Periodic (deriv V) P
  size : ∀ x,Phase.Time.radius (deriv X x) (deriv V x) ≤ 1/rootLower K
  jac : ∀ x,n₀ x=m*Phase.Time.radius (deriv X (A₀ x)) (deriv V (A₀ x))

theorem build_map (r : Layer C K m α P D B R₀ W₁ W₂ X V A₀ n₀ L₁) :
    CoordinateMap P K m A₀ n₀ (flatten A₀ X) (flatten A₀ V) := by
  let z := r.slice
  have a := r.chart
  have p := slope_period (a.flat_period r.flow.space.left)
  have q := slope_period (a.flat_period r.flow.space.right)
  have h (x) :
      Phase.Time.radius (deriv (flatten A₀ X) x) (deriv (flatten A₀ V) x)=1/z.u x^2 := by
    rw [r.slopes.1,r.slopes.2,Phase.Time.radius,Phase.Slice.tangent,Phase.Slice.tangent,
      div_pow,div_pow,←add_div,z.unit,Real.sqrt_div zero_le_one,Real.sqrt_one,
      Real.sqrt_sq (sq_nonneg _)]
  have l : Function.Periodic (fun x => m*Phase.Time.radius
      (deriv (flatten A₀ X) x) (deriv (flatten A₀ V) x)) P := by
    intro x
    dsimp only
    rw [p x,q x]
  have y (x) : z.u x^2≠0 := pow_ne_zero _ (z.positive x).ne'
  refine ⟨a.lift,?_,?_,?_,?_,p,q,fun x => (h x).trans_le (r.annulus x).1.2,?_⟩
  · intro x
    obtain ⟨s,rfl⟩ := a.onto x
    exact (a.chain (r.flow.first s)).differentiableAt
  · intro x
    obtain ⟨s,rfl⟩ := a.onto x
    exact (a.chain (r.flow.second s)).differentiableAt
  · rw [r.slopes.1]
    exact r.curve_trace.2.1.div (r.curve_trace.1.pow 2) y
  · rw [r.slopes.2]
    exact r.curve_trace.2.2.div (r.curve_trace.1.pow 2) y
  apply congrFun (same_loop a.loop (a.period_iff.mp l) _)
  intro x i
  dsimp only
  rw [h,r.density x i]
  change m/R₀ x=m*(1/rootOn A₀ R₀ (A₀ x)^2)
  rw [r.root_sq,a.match_on r.seam.2.2 i,mul_one_div]

theorem trim_realization {G₁ : Set ℝ} (r : Realization a b K H ρ U₁ U₂ Z₄ G₀)
    (s : G₁ ⊆ G₀) (l : ∀ᵐ t,t∈Ioo a b → t∈G₁) :
    Realization a b K H ρ U₁ U₂ Z₄ G₁ := by
  have c := r.motion.clock
  have v := r.motion.first
  have w := r.motion.second
  have u := r.tests
  have y := r.bending
  have z := r.length
  exact ⟨⟨⟨c.span,s.trans c.good,l,c.pos,c.finite,c.primitive⟩,r.motion.coeff,
    ⟨v.spatial,fun _ i => v.loop _ (s i),v.move,fun _ i => v.speed _ (s i),
      fun _ i => v.weak _ (s i)⟩,
    ⟨w.spatial,fun _ i => w.loop _ (s i),w.move,fun _ i => w.speed _ (s i),
      fun _ i => w.weak _ (s i)⟩,
    fun _ i => r.motion.tx _ (s i),fun _ i => r.motion.ty _ (s i)⟩,
    ⟨u.x,u.y,fun _ i => u.dx _ (s i),fun _ i => u.dy _ (s i)⟩,
    ⟨r.annulus.pos,fun _ i => r.annulus.bounds _ (s i)⟩,
    ⟨y.pos,fun _ i => y.lower _ (s i),fun _ i => y.first _ (s i),fun _ i => y.second _ (s i)⟩,
    ⟨z.pos,fun _ i => z.lower _ (s i),fun _ i => z.first _ (s i),fun _ i => z.second _ (s i)⟩⟩

end LengthLimit

end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.LengthLimit.wave
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.LengthLimit.slab
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.LengthLimit.build_map
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.LengthLimit.trim_realization
