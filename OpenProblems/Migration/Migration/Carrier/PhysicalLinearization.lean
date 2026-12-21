import Migration.Carrier.CombinedLift

/-! # The full moving differential in the manuscript normalization, with precise powers of the step -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {Y U : ℝ → ℝ → ℂ} {V : ℝ → Jet} {J : Set ℝ} {δ e τ x w : ℝ}

structure Remainders where
  slope : CellPoint → ℂ →L[ℝ] ℝ
  low : CellPoint → Fields →L[ℝ] ℝ
  high : CellPoint → Horizontal.High →L[ℝ] ℝ
  normal : CellPoint → Vertical.RealJet →L[ℝ] ℝ

namespace Remainders

structure Controlled (R : Remainders) (J : Set ℝ) (δ : ℝ) : Prop where
  slope : Coefficient J δ R.slope
  low : Coefficient J δ R.low
  high : Coefficient J δ R.high
  normal : Coefficient J δ R.normal

def value (R : Remainders) (Y U : ℝ → ℝ → ℂ) (V : ℝ → Jet) (w e τ x : ℝ) :=
  let q := (e,x,slowTime e τ,e*x)
  let a := da U τ x
  let b := da (da U) τ x
  let d := dt U τ x
  Horizontal.principal Y q a b d + e^2*R.slope q (a/drift) +
    e*R.low q (Horizontal.secondTime b d) + R.high q (Horizontal.extra U τ x) +
    (w + speedPower Y q * (V τ).J x + e * R.normal q (Vertical.entries (V τ) x w))

end Remainders

def normalized (Y X : ℝ → ℝ → ℂ) (e τ x : ℝ) :=
  normalDefect X τ x / ‖da Y (slowTime e τ) (e*x)‖

theorem physical_linearization (h : Control Y J δ) (r : Cyclic Y) (c : IsCompact J)
    (g : Follows Y J) :
    ∃ R : Remainders, R.Controlled J δ ∧
      ∀ e ∈ Icc (-δ) δ, e ≠ 0 → ∀ τ, slowTime e τ ∈ J → ∀ x U (V : ℝ → Jet) w,
      (∀ y, ContDiffAt ℝ ∞ (Function.uncurry U) (τ,y)) → ContDiff ℝ ∞ (V τ).v →
      HasDerivAt (fun s => (V s).v x) w τ →
      HasDerivAt (fun s => normalized Y (perturb (track Y e) (both Y e U V) s) e τ x)
        (R.value Y U V w e τ x) 0 := by
  obtain ⟨A,B,D,d,i,j,m⟩ := Horizontal.normalized h r c
  obtain ⟨L,l,n⟩ := Vertical.normalized h r c
  refine ⟨⟨A,B,D,L⟩,⟨d,i,j,l⟩,?_⟩
  intro e he b τ ht x U V w f v a
  have k := h.normalized_d r g he b ht (H := both Y e U V)
    (both_smooth h.base ht f v) (both_time h.base ht f a)
  let p := (e,x,slowTime e τ,e*x)
  have hp : p ∈ region J δ := ⟨he,ht⟩
  apply k.congr_deriv
  rw [both_fields h.base ht f v a,map_add,Horizontal.lift_fields f x,Vertical.lift_fields h.base ht a,
    m p hp,n p hp (V τ) w]
  rfl

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.physical_linearization
