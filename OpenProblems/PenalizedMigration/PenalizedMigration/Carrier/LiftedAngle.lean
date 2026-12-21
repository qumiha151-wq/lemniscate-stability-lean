import PenalizedMigration.Carrier.WindingPerturbation

/-! # Only the first angular derivative sees the affine part -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
open MigrationGeometry.RestartDuhamel
open PhysicalModes AngularReality AngleRecovery Charge
namespace Winding
set_option maxHeartbeats 425000
variable {h : ℝ} {hh : 0 < h} {m : ℝ} {z w : State h} {d : Launch}
variable {x : Spectrum h} {f : ℝ → ℝ} {t : Icc (0:ℝ) h}

def angle (m : ℝ) (f : ℝ → ℝ) (s : ℝ) := f s + m*s

theorem smooth_angle (m : ℝ) {n : ℕ∞ω} (p : ContDiff ℝ n f) : ContDiff ℝ n (angle m f) :=
  p.add (contDiff_const.mul contDiff_id)

theorem seam (m : ℝ) (p : Function.Periodic f period) (s : ℝ) :
    angle m f (s+period) = angle m f s + m*period := by
  rw [angle,angle,p,mul_add,add_assoc]

theorem angle_d (m : ℝ) (d : Differentiable ℝ f) :
    deriv (angle m f) = fun s => deriv f s + m := by
  funext s
  have h := ((d s).hasDerivAt.add ((hasDerivAt_id' s).const_mul m)).deriv
  rw [mul_one] at h
  exact h

theorem angle_dd (m : ℝ) (d : Differentiable ℝ f) :
    iteratedDeriv 2 (angle m f) = iteratedDeriv 2 f := by
  simp only [show (2:ℕ) = 1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_zero]
  rw [angle_d m d]
  exact funext fun _ => deriv_add_const m

theorem angle_d4 (m : ℝ) (d : Differentiable ℝ f) :
    iteratedDeriv 4 (angle m f) = iteratedDeriv 4 f := by
  simp only [iteratedDeriv_succ (n := 3),iteratedDeriv_succ (n := 2)]
  rw [angle_dd m d]

theorem fields (m : ℝ) (d : ContDiff ℝ 4 f)
    (j : reconstructedAngle x t = fun s => (f s : ℂ)) :
    Field.field (slope m x) t = (fun s => ((iteratedDeriv 1 (angle m f) s : ℝ):ℂ)) ∧
    Field.field (Field.secondRate x) t = (fun s => ((iteratedDeriv 2 (angle m f) s : ℝ):ℂ)) := by
  obtain ⟨u,v⟩ := spectral_first_two x t f d j
  have e := d.differentiable (by decide)
  rw [angle_dd m e,iteratedDeriv_one,angle_d m e]
  refine ⟨?_,v⟩
  funext s
  rw [slope,Field.field_add,u,bias_field,iteratedDeriv_one,Complex.ofReal_add]

end Winding

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Winding.seam
#print axioms MigrationGeometry.Carrier.Winding.angle_d4
#print axioms MigrationGeometry.Carrier.Winding.fields
