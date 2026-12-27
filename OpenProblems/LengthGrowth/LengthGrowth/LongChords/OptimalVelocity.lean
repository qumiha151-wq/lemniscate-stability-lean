import LengthGrowth.LongChords.InteriorConvergence

/-! # The optimal projection coefficients equal the negative physical velocity -/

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

variable {H : ℝ}

variable {ρ : ℝ → ℝ}

variable {Z₄ : ℝ → Phase.Slice P} {E₀ N₀ : ℝ → ℝ} {G₀ : Set ℝ}

open Phase.Time (actualMass actualLength Energy)
open Phase.Transport (Link Change)

theorem resolve_first {u v : ℝ} (p : 0<m) (k : 0<r) (d : r^4=x^2+y^2) :
    let b := m/(mean*r^2)
    let a := u*(x/r^2)+v*(y/r^2)
    let q := v*(x/r^2)-u*(y/r^2)
    let e := (x*u+y*v)/(2*r^3)
    (a*(3/(2*b)))*(x/r^2)-(q*(3/b))*(y/r^2)=
      -(-3*mean*r^2*((u*r-x*e)/r^2/(m/r))) := by
  dsimp only
  have h := cycle.mean_pos
  field_simp
  linear_combination -2*u*d

theorem resolve_second {u v : ℝ} (p : 0<m) (k : 0<r) (d : r^4=x^2+y^2) :
    let b := m/(mean*r^2)
    let a := u*(x/r^2)+v*(y/r^2)
    let q := v*(x/r^2)-u*(y/r^2)
    let e := (x*u+y*v)/(2*r^3)
    (a*(3/(2*b)))*(y/r^2)+(q*(3/b))*(x/r^2)=
      -(-3*mean*r^2*((v*r-y*e)/r^2/(m/r))) := by
  dsimp only
  have h := cycle.mean_pos
  field_simp
  linear_combination -2*v*d

end Balance
end Material
end Recovery

end

/-! ## Projection coefficients and exact interior dissipation -/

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

theorem projection :
    ∀ᵐ x ∂clockVol,opt1 m R₀ W₁ W₂ x= -row.slice.velocity mean row.slice.x (A₀ x) ∧
      opt2 m R₀ W₁ W₂ x= -row.slice.velocity mean row.slice.y (A₀ x) := by
  have q := row.flow.local_loss
  filter_upwards [interior_ae,ac_diff zero_lt_one q.first.1,ac_diff zero_lt_one q.second.1]
    with x i a b
  have e := row.flow.radial a b
  have p := q.data
  change opt1 m R₀ W₁ W₂ x= -row.slice.velocity mean (unitOn A₀ R₀ W₁) (A₀ x) ∧
    opt2 m R₀ W₁ W₂ x= -row.slice.velocity mean (unitOn A₀ R₀ W₂) (A₀ x)
  rw [row.velocity_formula row.seam.1 x i a e.differentiableAt,
    row.velocity_formula row.seam.2.1 x i b e.differentiableAt,e.deriv,
    row.density x (Ioo_subset_Icc_self i)]
  have z := stress_norm q.root_eq x
  exact ⟨resolve_first (u:=deriv W₁ x) (v:=deriv W₂ x) p.mass (p.pos _) z,
    resolve_second (u:=deriv W₁ x) (v:=deriv W₂ x) p.mass (p.pos _) z⟩

end Layer

theorem normal_coefficients (d : Moving C K m α R₀ W₁ W₂ X V L₁)
    (x a b : ℝ) :
    let u := W₁ x/R₀ x^2
    let v := W₂ x/R₀ x^2
    let A := parallelPart R₀ W₁ W₂ (deriv W₁) (deriv W₂) x
    let B := transversePart R₀ W₁ W₂ (deriv W₁) (deriv W₂) x
    let g := density m R₀ x
    opt1 m R₀ W₁ W₂ x*(a*u-b*v)+opt2 m R₀ W₁ W₂ x*(a*v+b*u)=
      a*(A*(3/(2*g)))+b*(B*(3/g)) := by
  intro u v A B g
  have h : u^2+v^2=1 := by
    have p := d.local_loss.data.pos x
    rw [show u=W₁ x/R₀ x^2 from rfl,show v=W₂ x/R₀ x^2 from rfl,div_pow,div_pow,←add_div,
      ←pow_mul,show 2*2=4 by decide,←stress_norm d.local_loss.root_eq,div_self (by positivity)]
  change ((A*(3/(2*g)))*u-(B*(3/g))*v)*(a*u-b*v)+
    ((A*(3/(2*g)))*v+(B*(3/g))*u)*(a*v+b*u)=_
  linear_combination (a*(A*(3/(2*g)))+b*(B*(3/g)))*h

theorem interior_exact (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (d : Distribution u₁ τ m₁ ν) :
    ∀ᵐ t ∂clockVol,t∈inside T τ →
      0<deriv τ t ∧
      (∀ g : ℝ → ℝ,Continuous g → ν t (field g)=deriv τ t*pair g (costAt m₁ Y₁ Y₂ t)) ∧
      Layer C (bound c M) (m₁ t) (deriv τ t) P (densityBound M C) (T+M^2)
        (limitRoot m₁ Y₁ Y₂ t) (limit1 m₁ Y₁ Y₂ t) (limit2 m₁ Y₁ Y₂ t)
        (lift Y₁ t) (lift Y₂ t) (potential m₁ τ ν Y₁ Y₂ t) (densityAt m₁ Y₁ Y₂ t) (ν t) := by
  obtain ⟨_,_,z⟩ := get_physical v₁ d
  filter_upwards [ae_restrict_of_ae z.no_stop,no_deficit v₁ d,layer_ae v₁ d] with t k r u i
  exact ⟨k i,r i (k i),u i (k i)⟩

end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.resolve_first
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.resolve_second
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Layer.projection
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.normal_coefficients
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.interior_exact
