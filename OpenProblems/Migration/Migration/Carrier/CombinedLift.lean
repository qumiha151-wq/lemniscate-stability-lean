import Migration.Carrier.OriginalVertical

/-! # Add the two physical perturbations and identify their common geometric derivative -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {Y U : ℝ → ℝ → ℂ} {V : ℝ → Jet} {J : Set ℝ} {δ e τ x w : ℝ}

def both (Y : ℝ → ℝ → ℂ) (e : ℝ) (U : ℝ → ℝ → ℂ) (V : ℝ → Jet) :=
  Horizontal.lift U + Vertical.lift Y e V

theorem fields_add {X H : ℝ → ℝ → ℂ} (d : ContDiff ℝ ∞ (X τ)) (b : ContDiff ℝ ∞ (H τ))
    (v : DifferentiableAt ℝ (fun s => X s x) τ)
    (w : DifferentiableAt ℝ (fun s => H s x) τ) :
    fields (X+H) τ x = fields X τ x + fields H τ x := by
  have a : perturb X H 1 = X+H := by
    funext t y
    simp [perturb,varyCurve,path]
  simpa only [a,one_smul] using fields_affine d b v w 1

variable (d : RegularOn Y J) (ht : slowTime e τ ∈ J)
  (f : ∀ y, ContDiffAt ℝ ∞ (Function.uncurry U) (τ,y)) (v : ContDiff ℝ ∞ (V τ).v)
  (a : HasDerivAt (fun s => (V s).v x) w τ)
include d ht f

theorem both_smooth (j : ContDiff ℝ ∞ (V τ).v) :
    ContDiff ℝ ∞ (both Y e U V τ) :=
  (Horizontal.lift_smooth (smooth_slice f)).add (Vertical.dressed_smooth _
    (Vertical.amplitude_smooth d ht) j)

include a

theorem both_time : DifferentiableAt ℝ (fun s => both Y e U V s x) τ :=
  (Horizontal.lift_d (f x)).add ((Vertical.moving_d
    (Vertical.amplitude_time d ht x).differentiableAt a).differentiableAt)

include v

theorem both_fields :
    fields (both Y e U V) τ x = fields (Horizontal.lift U) τ x + fields (Vertical.lift Y e V) τ x :=
  fields_add (Horizontal.lift_smooth (smooth_slice f))
    (Vertical.dressed_smooth _ (Vertical.amplitude_smooth d ht) v)
    (Horizontal.lift_d (f x)) (Vertical.moving_d
      (Vertical.amplitude_time d ht x).differentiableAt a).differentiableAt

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.fields_add
#print axioms MigrationGeometry.Carrier.Modulation.both_smooth
#print axioms MigrationGeometry.Carrier.Modulation.both_time
#print axioms MigrationGeometry.Carrier.Modulation.both_fields
