import SolitonClassification.Limits.HalfTranslation

/-! # Normalize primitives to zero mean and control both involutions -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

theorem Diff.unique {f g a : Wave} (x : Diff f a) (y : Diff g a)
    (z : avg f=avg g) : f=g := by
  let c := atPhase f 0-atPhase g 0
  have d (t : ℝ) : HasDerivAt (atPhase f-atPhase g) 0 t := by
    simpa only [sub_self] using (x t).sub (y t)
  have e : f-g=c • (1:Wave) := by
    apply wave_ext
    intro t
    change atPhase f t-atPhase g t=c*1
    rw [mul_one]
    exact is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt)
      (fun t => (d t).deriv) t 0
  have v := congrArg avg e
  rw [map_sub,z,sub_self,avg_const] at v
  rw [←v,zero_smul] at e
  exact sub_eq_zero.mp e

theorem Diff.translate {f a : Wave} (p : Diff f a) : Diff (flip f) (flip a) := by
  intro t
  rw [funext (flip_at f),flip_at]
  simpa only [Function.comp_def,mul_one] using
    (p (t+cycle/2)).comp t ((hasDerivAt_id' t).add_const (cycle/2))

theorem flip_r : flip r=r := by
  have v := r_d.translate
  rw [map_sub,flip_u,map_smul,map_one] at v
  exact v.unique r_d (flip_mean _)

theorem reflect_u : reflect u=u := by rw [u,reflected_pow,reflect_m]
theorem reflect_U : reflect U=U := by rw [U,map_smul,reflect_m]

theorem reflect_r : reflect r= -r := by
  have z := invert_reflect u
  rw [reflect_u] at z
  rw [r,map_smul,←neg_eq_iff_eq_neg.mpr z,smul_neg]

theorem r_mean : avg r=0 := odd_zero reflect_r

theorem flip_G : flip G=G := by rw [G,map_mul,flip_U,flip_v,neg_mul_neg]

theorem reflect_G : reflect G= -G := by rw [G,reflected_mul,reflect_U,reflect_v,mul_neg]

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Diff.unique
#print axioms ClosedSimilarity.Limits.Selected.flip_r
#print axioms ClosedSimilarity.Limits.Selected.reflect_r
#print axioms ClosedSimilarity.Limits.Selected.r_mean
