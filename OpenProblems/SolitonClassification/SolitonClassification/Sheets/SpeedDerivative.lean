import SolitonClassification.Sheets.ScalarVelocity

/-! # Directional derivative of the scalar reading in the three moving coordinates -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Sheets
open Cycles Cycles.Discrete Reflection SlowStress Mirror
theorem speed_diff {w : ℝ} (i : 0<w) (u v a b d : ℝ) :
    fderiv ℝ speedValue (w,0,0,u,v) (a,b,d,0,0)=
      widthTime/√w*(v*b-u*(a/2+d)/w) := by
  let q : ℝ → Reading := fun t => (w+t*a,t*b,t*d,u,v)
  have j : q 0=(w,0,0,u,v) := by simp [q]
  have h (r : ℝ) : HasDerivAt (fun t => t*r) r 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).mul_const r
  have A := (h a).const_add w
  have t : HasDerivAt q (a,b,d,0,0) 0 :=
    A.prodMk ((h b).prodMk ((h d).prodMk (hasDerivAt_const _ _)))
  have g : HasFDerivAt speedValue (fderiv ℝ speedValue (w,0,0,u,v)) (q 0) := by
    rw [j]
    exact ((speed_smooth i u v).differentiableAt (by simp)).hasFDerivAt
  apply (g.comp_hasDerivAt 0 t).unique
  have y := i.ne'
  have e := (A.sqrt (by simpa using y)).mul
    ((hasDerivAt_const (0:ℝ) widthTime).div (A.add (h d)) (by simpa using y))
  apply (e.mul (((h b).cos.const_mul u).add ((h b).sin.const_mul v))).congr_deriv
  simp
  have k := Real.sqrt_pos.mpr i
  field_simp
  ring_nf
  rw [Real.sq_sqrt i.le]
  ring
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.speed_diff
