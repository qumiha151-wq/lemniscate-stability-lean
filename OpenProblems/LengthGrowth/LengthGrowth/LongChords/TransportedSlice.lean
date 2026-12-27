import LengthGrowth.LongChords.PhaseFields

/-! # Recover closure, mass and the two spatial derivatives -/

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

variable {U₁ U₂ : ℝ → ℝ → ℝ} {κ : ℝ} {χ : ℝ → ℝ}
  {A₁ A₂ : ℝ → ℝ → ℝ → ℝ} {D₁ : ℝ → ℝ}

variable {F G : ℝ → ℝ → ℝ}

open Frenet Dissipation.Gradient Oscillation.Rotor Planar
variable {R₀ W₁ W₂ Z₁ Z₂ : ℝ → ℝ}

variable {δ U₀ : ℝ}

variable {I₀ : Set ℝ}

variable {r₀ a₀ b₀ L₀ : ℝ} {N₁ J₁ : ℝ → ℝ → ℝ}

variable {r₁ : ℝ → ℝ}

variable {E₁ : ℕ → ℝ → ℝ}

variable {W : ℝ → (ℝ → ℝ) → ℝ}

variable {A₀ n₀ H₀ : ℝ → ℝ} {A₃ : ℝ → ℝ → ℝ}

variable {A₄ n₄ X₄ : ℝ → ℝ} {d₁ d₂ : ℝ}

variable {v₀ : ℕ → ℝ}

variable {d₃ : ℝ} {W₀ : ℝ → (ℝ → ℝ) → ℝ}

variable {R₃ Z₃ A₅ : ℝ → ℝ}

variable {H₁ H₂ : ℝ}

variable {z₀ : Phase.Slice P}

namespace Layer

variable (row : Layer C K m α P D B R₀ W₁ W₂ X V A₀ n₀ L₁)
include row

theorem unit_loop (f) : Function.Periodic (unitOn A₀ R₀ f) P := by
  intro x
  rw [unitOn,unitOn,row.chart.wrapped_period _ x,row.chart.wrapped_period _ x]

theorem root_loop : Function.Periodic (rootOn A₀ R₀) P := by
  intro x
  rw [rootOn,rootOn,row.chart.wrapped_period _ x]

theorem unit_sphere (x) : unitOn A₀ R₀ W₁ x^2+unitOn A₀ R₀ W₂ x^2=1 := by
  have k := row.root_pos' x
  rw [unitOn,unitOn,div_pow,div_pow,←add_div,←row.sphere,←pow_mul,show 2*2=4 by decide,
    div_self (by positivity)]

theorem tangent_on (e : f 0=f 1) (a : EqOn (deriv g) (tangent m R₀ f) (Icc 0 1))
    (i : x∈Icc (0:ℝ) 1) :
    unitOn A₀ R₀ f (A₀ x)/rootOn A₀ R₀ (A₀ x)^2=deriv g x/n₀ x := by
  have k := row.flow.local_loss.data
  have p := k.pos x
  have b := k.mass
  rw [row.root_sq,unitOn,row.chart.match_on e i,row.chart.match_on row.seam.2.2 i,
    row.density _ i,a i,tangent]
  field_simp

theorem closed (e : f 0=f 1) (a : EqOn (deriv g) (tangent m R₀ f) (Icc 0 1))
    (h : AbsolutelyContinuousOnInterval g 0 1) (u : Periodic g) :
    (∫ x in 0..P,unitOn A₀ R₀ f x/rootOn A₀ R₀ x^2)=0 := by
  have l : Function.Periodic (fun x => unitOn A₀ R₀ f x/rootOn A₀ R₀ x^2) P := by
    intro x
    simp only [row.unit_loop _ x,row.root_loop x]
  rw [row.chart.circle l]
  refine Eq.trans (b:=∫ x in (0:ℝ)..1,deriv g x) ?_ ?_
  · apply intervalIntegral.integral_congr
    intro x i
    rw [uIcc_of_le zero_le_one] at i
    dsimp only
    rw [row.tangent_on e a i,div_mul_cancel₀ _ (row.chart.positive x).ne']
  rw [h.integral_deriv_eq_sub,bdry u,sub_self]

def slice (row : Layer C K m α P D B R₀ W₁ W₂ X V A₀ n₀ L₁) : Phase.Slice P where
  period := row.chart.period
  u := rootOn A₀ R₀
  x := unitOn A₀ R₀ W₁
  y := unitOn A₀ R₀ W₂
  au := row.root_rate.ac
  ax := (row.unit_rate row.pair_stress.1).ac
  ay := (row.unit_rate row.pair_stress.2).ac
  positive := fun x => Real.sqrt_pos.mpr (row.root_pos' x)
  unit := row.unit_sphere
  loopU := by simpa using row.root_loop 0
  loopX := by simpa using row.unit_loop W₁ 0
  loopY := by simpa using row.unit_loop W₂ 0
  closeX := row.closed row.seam.1 row.flow.dx (LocAC.lip row.flow.space.one 0 1) row.flow.space.left
  closeY := row.closed row.seam.2.1 row.flow.dy (LocAC.lip row.flow.space.two 0 1) row.flow.space.right

theorem mass : row.slice.mass=m := by
  have q : Function.Periodic (fun x => rootOn A₀ R₀ x^2) P := fun x => congrArg (·^2) (row.root_loop x)
  change (∫ x in 0..P,rootOn A₀ R₀ x^2)=m
  rw [row.chart.circle q]
  refine Eq.trans (b:=∫ _ in (0:ℝ)..1,m) ?_ (by simp)
  apply intervalIntegral.integral_congr
  intro x j
  rw [uIcc_of_le zero_le_one] at j
  dsimp only
  rw [row.root_sq,row.chart.match_on row.seam.2.2 j,row.density _ j,
    mul_div_cancel₀ _ (row.flow.local_loss.data.pos _).ne']

end Layer

end Balance
end Material
end Recovery

end

/-! ## Spatial traces and tangent recovery -/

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

variable {U₁ U₂ : ℝ → ℝ → ℝ} {κ : ℝ} {χ : ℝ → ℝ}
  {A₁ A₂ : ℝ → ℝ → ℝ → ℝ} {D₁ : ℝ → ℝ}

variable {F G : ℝ → ℝ → ℝ}

open Frenet Dissipation.Gradient Oscillation.Rotor Planar
variable {R₀ W₁ W₂ Z₁ Z₂ : ℝ → ℝ}

variable {δ U₀ : ℝ}

variable {I₀ : Set ℝ}

variable {r₀ a₀ b₀ L₀ : ℝ} {N₁ J₁ : ℝ → ℝ → ℝ}

variable {r₁ : ℝ → ℝ}

variable {E₁ : ℕ → ℝ → ℝ}

variable {W : ℝ → (ℝ → ℝ) → ℝ}

variable {A₀ n₀ H₀ : ℝ → ℝ} {A₃ : ℝ → ℝ → ℝ}

variable {A₄ n₄ X₄ : ℝ → ℝ} {d₁ d₂ : ℝ}

variable {v₀ : ℕ → ℝ}

variable {d₃ : ℝ} {W₀ : ℝ → (ℝ → ℝ) → ℝ}

variable {R₃ Z₃ A₅ : ℝ → ℝ}

variable {H₁ H₂ : ℝ}

variable {z₀ : Phase.Slice P}

namespace Layer

variable (row : Layer C K m α P D B R₀ W₁ W₂ X V A₀ n₀ L₁)
include row

theorem coordinates (e : f 0=f 1) (a : EqOn (deriv g) (tangent m R₀ f) (Icc 0 1))
    (l : Periodic g) (d : ∀ x,DifferentiableAt ℝ g x) :
    deriv (flatten A₀ g)=row.slice.tangent (unitOn A₀ R₀ f) := by
  have p := row.chart.period_iff.mp (slope_period (row.chart.flat_period l))
  have r : Function.Periodic (row.slice.tangent (unitOn A₀ R₀ f)) P := by
    intro x
    change unitOn A₀ R₀ f (x+P)/rootOn A₀ R₀ (x+P)^2=unitOn A₀ R₀ f x/rootOn A₀ R₀ x^2
    rw [row.unit_loop _ x,row.root_loop x]
  have k := row.chart.period_iff.mp r
  have j : EqOn (fun y => deriv (flatten A₀ g) (A₀ y))
      (fun y => row.slice.tangent (unitOn A₀ R₀ f) (A₀ y)) (Icc 0 1) := by
    intro y h
    exact (row.chart.chain (d y)).deriv.trans (row.tangent_on e a h).symm
  funext x
  obtain ⟨y,rfl⟩ := row.chart.onto x
  exact congrFun (same_loop p k j) y

theorem slopes :
    deriv (flatten A₀ X)=row.slice.tangent row.slice.x ∧
    deriv (flatten A₀ V)=row.slice.tangent row.slice.y :=
  ⟨row.coordinates row.seam.1 row.flow.dx row.flow.space.left row.flow.first,
    row.coordinates row.seam.2.1 row.flow.dy row.flow.space.right row.flow.second⟩

theorem annulus (x) :
    1/row.slice.u x^2∈Icc (1/√(2*K)) (1/rootLower K) ∧ row.slice.u x^4≤2*K := by
  have p := row.root_pos' x
  have y := row.limits x
  change 1/rootOn A₀ R₀ x^2∈_ ∧ rootOn A₀ R₀ x^4≤_
  rw [show 4=2*2 by decide,pow_mul,row.root_sq]
  exact ⟨⟨one_div_le_one_div_of_le p (Real.le_sqrt_of_sq_le y.2),
    one_div_le_one_div_of_le (root_pos row.flow.band.pos) (row.root_floor x)⟩,y.2⟩

theorem curve_trace :
    Continuous row.slice.u ∧ Continuous row.slice.x ∧ Continuous row.slice.y := by
  have p := row.flow.local_loss
  have c := wrapped_cont row.flow.root_ac row.seam.2.2 row.chart
  have k := c.pow 2
  have d (x) := (sq_pos_of_pos (row.root_pos' x)).ne'
  exact ⟨c.sqrt,(wrapped_cont p.first.1 row.seam.1 row.chart).div k d,
    (wrapped_cont p.second.1 row.seam.2.1 row.chart).div k d⟩

end Layer

end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Layer.closed
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Layer.mass
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Layer.slopes
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Layer.annulus
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Layer.curve_trace
