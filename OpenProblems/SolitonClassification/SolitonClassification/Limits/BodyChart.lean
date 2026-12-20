import SolitonClassification.Limits.RecoveredAngles

/-! # The derivative of the stress-normalized coordinate chart at the circle -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

namespace Response
open Phased

def coord (z : State) := (X z/√(Phased.W z),Y z/√(Phased.W z))
def direction (q : ℝ) (z : State) := (X z,bend q z)

theorem coord_at (q : ℝ) : coord (circle q)=(0,q) := by
  simp [coord,X,Y,Phased.W,circle]

theorem coord_smooth {z : State} (h : 0<Phased.W z) : ContDiffAt ℝ ω coord z := by
  unfold coord X Y Phased.W
  unfold Phased.W at h
  fun_prop (disch:=positivity)

theorem coord_d (q : ℝ) (z : State) : fderiv ℝ coord (circle q) z=direction q z := by
  let f (t : ℝ) := circle q+t • z
  have d : HasDerivAt f z 0 := by
    simpa only [one_smul] using!
      ((hasDerivAt_id' (0:ℝ)).smul_const z).const_add (circle q)
  have i : f 0=circle q := by simp [f]
  have k : HasFDerivAt coord (fderiv ℝ coord (circle q)) (f 0) := by
    rw [i]
    exact ((coord_smooth (z:=circle q) zero_lt_one).differentiableAt (by norm_num)).hasFDerivAt
  apply (k.comp_hasDerivAt _ d).unique
  have e := left_d (right_d (right_d d))
  have u : (f 0).2.2.1=1 := by rw [i];rfl
  have b := e.sqrt (by rw [u];norm_num)
  have j : √((f 0).2.2.1)≠0 := by rw [u,Real.sqrt_one];exact one_ne_zero
  apply (((left_d d).div b j).prodMk ((left_d (right_d d)).div b j)).congr_deriv
  rw [u,Real.sqrt_one,i]
  simp only [direction,bend,X,Y,Phased.W,circle,Prod.mk.injEq]
  constructor <;> ring

end Response

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Response.coord_at
#print axioms ClosedSimilarity.Limits.Selected.Response.coord_smooth
#print axioms ClosedSimilarity.Limits.Selected.Response.coord_d
