import Migration.Carrier.LiftDerivatives

/-! # The exact low and high derivative decomposition for every smooth horizontal test -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
namespace Horizontal
variable {U : ℝ → ℝ → ℂ} {τ x : ℝ}

def lift (U : ℝ → ℝ → ℂ) (τ : ℝ) := liftU (U τ)

abbrev High := ℂ × ℂ × ℂ × ℂ × ℂ × ℂ

def high (x : ℝ) (q : High) : Fields :=
  let a := q.1
  let b := q.2.1
  let c := q.2.2.1
  let d := q.2.2.2.1
  (shape x*a/drift,
   (deriv shape x*a + shape x*b)/drift,
   (a + (deriv (deriv shape) x*a + 2*deriv shape x*b + shape x*c))/drift,
   (b + (drive shape x*a + 3*deriv (deriv shape) x*b + 3*deriv shape x*c + shape x*d))/drift,
   P x/drift * q.2.2.2.2.1 - Q x/drift * q.2.2.2.2.2)

def extra (U : ℝ → ℝ → ℂ) (τ x : ℝ) : High :=
  let f := drive (U τ)
  (f x,deriv f x,deriv (deriv f) x,drive f x,dt (da U) τ x,dt (da (da U)) τ x)

theorem lift_time (d : ContDiffAt ℝ ∞ (Function.uncurry U) (τ,x)) :
    dt (lift U) τ x = dt U τ x + P x/drift * dt (da U) τ x -
      Q x/drift * dt (da (da U)) τ x :=
  (((time_slice d).add ((time_slice (da_smooth d)).const_mul _)).sub
    ((time_slice (da_smooth (da_smooth d))).const_mul _)).deriv

theorem lift_fields (d : ∀ y, ContDiffAt ℝ ∞ (Function.uncurry U) (τ,y)) (x : ℝ) :
    fields (lift U) τ x = low (da U τ x) (da (da U) τ x) (dt U τ x) +
      high x (extra U τ x) := by
  have h := smooth_slice d
  simp only [fields,lift_time (d x)]
  unfold lift
  rw [lift_three h,lift_two h,lift_one h,lift_frame h]
  simp [low,secondTime,Scale.column,high,extra,row₁,row₂,row₃,drive,da,add_div,add_sub_assoc]

end Horizontal

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.Horizontal.lift_time
#print axioms MigrationGeometry.Carrier.Modulation.Horizontal.lift_fields
