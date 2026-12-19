import SolitonClassification.Limits.ScaleField

/-! # The analytic branch is a trajectory at the comparison frequency -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

namespace Scaled
variable {r s e y : ℝ} {z : Box} (a : Scaled r s e y z)
include a

theorem scaled_d (x : ℝ) :
    HasDerivAt (comparePath r s z)
      (waveField r x (comparePath r s z x)) x := by
  have j := a.up (r*x)
  have k := a.ratio
  have v := hasDerivAt_const_mul (x:=x) r
  have m := ((a.chi_d _).const_mul s).comp x v
  have n := ((a.eta_d _).const_mul s).comp x v
  have w := ((((hasDerivAt_const _ s).div (a.u_d _) j.ne').pow 2).comp x v)
  apply (m.prodMk (n.prodMk (w.prodMk ((hasDerivAt_const x (1:ℝ)).prodMk
    (hasDerivAt_const x (0:ℝ)))))).congr_deriv
  rw [waveField,phase,comparePath,a.scaled_field]
  simp only [triple]
  ext <;> try rfl
  · field_simp
    linear_combination (M (r*x+crest)^2*lapse z (r*x)+eta z (r*x)*twist z (r*x))*a.link
  · field_simp
    linear_combination (-V (r*x+crest)*lapse z (r*x)-chi z (r*x)*twist z (r*x))*a.link
  norm_num [Pi.div_apply]
  field_simp
  linear_combination V (r*x+crest)*force z (r*x)*lapse z (r*x)*a.link

theorem trajectory : Trajectory r (comparePath r s z) := by
  refine ⟨a.fast,fun x => sq_pos_of_pos (div_pos a.ratio (a.up _)),fun x => ?_,a.scaled_d⟩
  rw [phase,comparePath,a.scaled_speed]
  exact div_pos a.ratio (a.dp _)

end Scaled

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.Scaled.trajectory
