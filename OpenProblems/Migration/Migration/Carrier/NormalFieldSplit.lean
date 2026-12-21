import Migration.Carrier.NormalInputsPeriodic

/-! # The two normal matrices reproduce the actual derivatives at every space-time point -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
namespace Vertical
variable {Y : ℝ → ℝ → ℂ} {J : Set ℝ} {δ e : ℝ}
variable {τ t x : ℝ} {n : ℕ}
variable {V : ℝ → Jet} {w : ℝ}

def moving (Z : ℝ → ℝ → ℂ) (V : ℝ → Jet) (τ : ℝ) := dressed (Z τ) (V τ)

def lift (Y : ℝ → ℝ → ℂ) (e : ℝ) (V : ℝ → Jet) := moving (amplitude Y e) V

theorem moving_d {Z : ℝ → ℝ → ℂ} (d : DifferentiableAt ℝ (fun s => Z s x) τ)
    (v : HasDerivAt (fun s => (V s).v x) w τ) :
    HasDerivAt (fun s => moving Z V s x)
      (Z τ x * (N x*(w:ℂ)) + dt Z τ x * (N x*((V τ).v x:ℂ))) τ := by
  apply ((d.hasDerivAt.mul_const (N x)).mul v.ofReal_comp).congr_deriv
  unfold dt
  ring

theorem moving_fields {Z : ℝ → ℝ → ℂ} (s : ContDiff ℝ ∞ (Z τ))
    (d : DifferentiableAt ℝ (fun t => Z t x) τ) (v : HasDerivAt (fun t => (V t).v x) w τ) :
    let a := matrix x (entries (V τ) x w)
    fields (moving Z V) τ x = main (Z τ x) a + mix (changes Z τ x) a := by
  have l : dt (moving Z V) τ x = _ := (moving_d d v).deriv
  simp only [fields,l,matrix_apply,components_eq]
  unfold moving
  rw [dressed_three _ _ s,dressed_two _ _ s,dressed_one _ _ s,dressed_frame _ _ s]
  simp only [changes,da,main,mix,Prod.mk_add_mk,add_assoc]

theorem lift_fields (d : RegularOn Y J) (h : slowTime e τ ∈ J)
    (v : HasDerivAt (fun s => (V s).v x) w τ) :
    let q := (e,x,slowTime e τ,e*x)
    let a := entries (V τ) x w
    fields (lift Y e V) τ x = baseMap Y q a + e • driftMap Y q a := by
  intro q a
  rw [baseMap_apply (q := q) d h,driftMap_apply (q := q) d h,lift,
    moving_fields (amplitude_smooth d h) (amplitude_time d h x).differentiableAt v,
    changes_eq d h,(mix_smul _ _ _).1]
  rfl

end Vertical

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.Vertical.moving_d
#print axioms MigrationGeometry.Carrier.Modulation.Vertical.moving_fields
#print axioms MigrationGeometry.Carrier.Modulation.Vertical.lift_fields
