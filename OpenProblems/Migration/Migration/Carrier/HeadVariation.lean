import Migration.Carrier.OffEquation

/-! # Differentiate the order-one coefficient on the balanced locus and project exactly -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {z a v : ℝ → ℂ} {s : ℝ} {h j w : ℂ}

theorem mass_d (d : HasDerivAt z h s) : HasDerivAt (fun t => mass (z t)) (mass h) s := by
  have e (y : ℂ) : mass y = (3*y + conj y)/6 := by
    apply Complex.ext <;> simp [mass] <;> ring
  simp only [e]
  exact ((d.const_mul 3).add (conj_d d)).div_const 6

def linearHead (z a h j w : ℂ) (x : ℝ) :=
  transverse x (((3*stress:ℝ):ℂ) * (linearPhase z a h j w/z))

theorem linear_mean (z a h j w : ℂ) :
    meanN (linearHead z a h j w) = ((3*stress:ℝ):ℂ) * mass (linearPhase z a h j w / z) :=
  (mean_transverse _).trans (mass_scale _ _)

variable (d : HasDerivAt z h s) (f : HasDerivAt a j s) (g : HasDerivAt v w s)
    (u : z s ≠ 0) (p : v s = phaseRate (z s) (a s))
include d f g u p

theorem reduced_d :
    HasDerivAt (fun r => (v r - phaseRate (z r) (a r)) / z r)
      (linearPhase (z s) (a s) h j w / z s) s := by
  apply ((phase_residual_d d f g u).div d u).congr_deriv
  rw [p,sub_self,zero_mul,sub_zero]
  field_simp

theorem head_d (x : ℝ) :
    HasDerivAt (fun r => headTerm (z r) (a r) (v r) x)
      (linearHead (z s) (a s) h j w x) s :=
  transverse_d ((reduced_d d f g u p).const_mul _) _

theorem head_mean_d :
    HasDerivAt (fun r => meanN (headTerm (z r) (a r) (v r)))
      (meanN (linearHead (z s) (a s) h j w)) s := by
  simp only [head_mean,linear_mean]
  exact (mass_d (reduced_d d f g u p)).const_mul _

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.mass_d
#print axioms MigrationGeometry.Carrier.Modulation.reduced_d
#print axioms MigrationGeometry.Carrier.Modulation.head_d
#print axioms MigrationGeometry.Carrier.Modulation.head_mean_d
