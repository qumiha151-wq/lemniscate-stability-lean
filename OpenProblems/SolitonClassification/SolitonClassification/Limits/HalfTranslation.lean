import SolitonClassification.Limits.AngleCoefficient

/-! # The half-period translation acting on the oscillator and its mean-zero primitive -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

def flip : Wave →ₐ[ℝ] Wave where
  toFun f := f.comp ⟨fun x => x+((cycle/2:ℝ):AddCircle cycle), continuous_id.add continuous_const⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

theorem flip_at (f : Wave) (t : ℝ) :
    atPhase (flip f) t=atPhase f (t+cycle/2) := by
  rw [atPhase,atPhase,AddCircle.coe_add];rfl

theorem flip_mean (f : Wave) : avg (flip f)=avg f := by
  rw [avg_eq,avg_eq]
  simp only [flip_at]
  rw [intervalIntegral.integral_comp_add_right,zero_add,add_comm cycle,
    (at_p f).intervalIntegral_add_eq _ 0,zero_add]

theorem flip_zero {f : Wave} (e : flip f= -f) : avg f=0 := by
  have j := flip_mean f
  rw [e,map_neg] at j
  linarith

open BernoulliGeometry in
theorem half_motion (t : ℝ) : M (t+cycle/2)= -M t ∧ V (t+cycle/2)= -V t := by
  have j : BernoulliGeometry.angle (t+cycle/2)=BernoulliGeometry.angle t+π := by
    rw [←angle_arc (BernoulliGeometry.angle t+π),arc_shift_pi,arc_angle]
  simp [M,V,j,height,root,BernoulliGeometry.slope,sin_add_pi,cos_add_pi,neg_div]

theorem flip_m : flip mW= -mW := by
  apply wave_ext
  intro t
  change atPhase (flip mW) t= -atPhase mW t
  rw [flip_at,at_m,at_m,add_right_comm,(half_motion _).1]

theorem flip_v : flip vW= -vW := by
  apply wave_ext
  intro t
  change atPhase (flip vW) t= -atPhase vW t
  rw [flip_at,at_v,at_v,add_right_comm,(half_motion _).2]

theorem flip_u : flip u=u := by rw [u,map_pow,flip_m,neg_sq]

theorem flip_U : flip U= -U := by rw [U,map_smul,flip_m,smul_neg]

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.flip_mean
#print axioms ClosedSimilarity.Limits.Selected.flip_m
#print axioms ClosedSimilarity.Limits.Selected.flip_v
#print axioms ClosedSimilarity.Limits.Selected.flip_u
