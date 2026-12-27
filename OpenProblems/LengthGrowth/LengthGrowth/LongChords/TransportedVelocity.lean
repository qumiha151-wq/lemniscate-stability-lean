import LengthGrowth.LongChords.TransportedSlice

/-! # Projection of the residual velocity into phase variables -/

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

theorem velocity_loop (f) :
    Function.Periodic (row.slice.velocity mean (unitOn A₀ R₀ f)) P := by
  have u : Function.Periodic row.slice.u P := row.root_loop
  have l := row.unit_loop f
  intro x
  simp only [Phase.Slice.velocity,u x,l x,slope_period u x,slope_period l x]

theorem velocity_formula (e : f 0=f 1) (x : ℝ) (i : x∈Ioo (0:ℝ) 1)
    (a : DifferentiableAt ℝ f x) (b : DifferentiableAt ℝ R₀ x) :
    row.slice.velocity mean (unitOn A₀ R₀ f) (A₀ x)=
      -3*mean*R₀ x^2*((deriv f x*R₀ x-f x*deriv R₀ x)/R₀ x^2/n₀ x) := by
  have j := Ioo_subset_Icc_self i
  have p := row.flow.local_loss.data.pos x
  have r := row.chart.deriv_on (g:=wrapped A₀ R₀) (fun _ => row.chart.match_on row.seam.2.2) i b
  have y := row.chart.deriv_on (g:=wrapped A₀ f) (fun _ => row.chart.match_on e) i a
  have k : DifferentiableAt ℝ row.slice.u (A₀ x) := (r.sqrt (row.root_pos' _).ne').differentiableAt
  have z : DifferentiableAt ℝ (unitOn A₀ R₀ f) (A₀ x) :=
    y.differentiableAt.div (r.differentiableAt.pow 2) (sq_pos_of_pos (row.root_pos' _)).ne'
  have l : EqOn (fun t => row.slice.u (A₀ t)^2*unitOn A₀ R₀ f (A₀ t))
      (fun t => f t/R₀ t) (Icc 0 1) := by
    intro t d
    have g := row.flow.local_loss.data.pos t
    change rootOn A₀ R₀ (A₀ t)^2*unitOn A₀ R₀ f (A₀ t)=f t/R₀ t
    rw [row.root_sq,unitOn,row.chart.match_on e d,row.chart.match_on row.seam.2.2 d]
    field_simp
  have h := (row.chart.deriv_on (g:=fun t => row.slice.u t^2*unitOn A₀ R₀ f t)
    l i (a.div b p.ne')).deriv
  have m : row.slice.u (A₀ x)^4=R₀ x^2 := by
    change rootOn A₀ R₀ (A₀ x)^4=_
    rw [show 4=2*2 by decide,pow_mul,row.root_sq,row.chart.match_on row.seam.2.2 j]
  rw [row.slice.velo_formula z k,m,h,(a.hasDerivAt.fun_div b.hasDerivAt p.ne').deriv]

end Layer

end Balance
end Material
end Recovery

end

/-! ## Projected velocity from the common flux -/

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

def layerFlux (m α : ℝ) (R₀ W₁ W₂ : ℝ → ℝ) :=
  phaseFlux R₀ W₁ W₂ (forcePart m α R₀ W₁) (forcePart m α R₀ W₂)

theorem reduced_flux (p : 0<m) (r : 0<x) (a b d α : ℝ) :
    (m/x)*(α*((-3*(1/(m/(mean*x^2))))*b))-
      (m*a/x^4)*((-3*α*mean/(5*m))*(5*x^4*d))=
    α*((-3*mean*x^2*((b*x-a*d)/x^2/(m/x)))*(m/x)) := by
  have w := cycle.mean_pos
  field_simp
  ring

namespace Layer

variable (row : Layer C K m α P D B R₀ W₁ W₂ X V A₀ n₀ L₁)
include row

theorem speed_density (e : f 0=f 1) (a : Phase.AC2 1 f)
    (l : EqOn (deriv g) (tangent m R₀ f) (Icc 0 1)) :
    ∀ᵐ x ∂clockVol,n₀ x*forcePart m α R₀ f x-deriv g x*layerFlux m α R₀ W₁ W₂ x=
      α*(row.slice.velocity mean (unitOn A₀ R₀ f) (A₀ x)*n₀ x) := by
  filter_upwards [row.flow.primitive_flux,interior_ae,ac_diff zero_lt_one a.1,
    ac_diff zero_lt_one row.flow.root_ac] with x j i u h
  have y := Ioo_subset_Icc_self i
  have k := row.flow.local_loss.data
  rw [row.velocity_formula e x i u h,layerFlux,j,(h.hasDerivAt.fun_pow 5).deriv,l y,
    row.density _ y,tangent,forcePart,response,Frenet.density]
  simp only [Nat.cast_ofNat,show 5-1=4 by decide]
  exact reduced_flux k.mass (k.pos _) _ _ _ _

theorem force_sq (a : Phase.AC2 1 f) : Phase.Sq 1 (forcePart m α R₀ f) :=
  sq_ct (f:=fun _ => α) continuous_const (response_sq row.flow.local_loss.data a)

theorem flux_sq : Phase.Sq 1 (layerFlux m α R₀ W₁ W₂) :=
  (phaseFlux_bound row.flow (row.force_sq row.flow.local_loss.first)
    (row.force_sq row.flow.local_loss.second)).1

theorem speed_pair (e : f 0=f 1) (a : Phase.AC2 1 f)
    (l : EqOn (deriv g) (tangent m R₀ f) (Icc 0 1)) (h : LipschitzWith C.toNNReal g)
    (i : Continuous φ) (j : Function.Periodic φ P) :
    netRead φ A₀ n₀ (deriv g) (forcePart m α R₀ f) (layerFlux m α R₀ W₁ W₂)=
      α*Phase.pair P φ (row.slice.velocity mean (unitOn A₀ R₀ f)) := by
  have b : Phase.Sq 1 (loadTest φ A₀ n₀) := sq_ct (i.comp row.chart.cont) row.chart.square
  have c : Phase.Sq 1 (loadTest φ A₀ (deriv g)) :=
    sq_ct (i.comp row.chart.cont) (slope_sq h)
  have p : Function.Periodic
      (fun x => φ x*row.slice.velocity mean (unitOn A₀ R₀ f) x) P :=
    j.mul (row.velocity_loop _)
  rw [netRead,pair,pair,←intervalIntegral.integral_sub (b.prod (row.force_sq a))
    (c.prod row.flux_sq),Phase.pair,row.chart.circle p,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le zero_le_one]
  filter_upwards [row.speed_density e a l] with x r
  simp only [loadTest]
  linear_combination φ (A₀ x)*r

end Layer

end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Layer.velocity_loop
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Layer.velocity_formula
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Layer.speed_density
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Layer.speed_pair
