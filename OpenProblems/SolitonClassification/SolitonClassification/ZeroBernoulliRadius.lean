import SolitonClassification.ZeroBernoulliModel

noncomputable section
namespace ClosedSimilarity.AxisReturn.ZeroAngle.Bernoulli
open Real Set SolitonClassification.Rotating
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem radius_sq (L s : ℝ) :
    rotatingX (seed (parameters L)) s^2+rotatingY (seed (parameters L)) s^2=5/6*k s^2 := by
  let a:=seed (parameters L)
  have cart : rotatingX a s^2+rotatingY a s^2=rotatingP a s^2+rotatingQ a s^2 := by
    dsimp only [rotatingX,rotatingY,profileX,profileY]
    linear_combination (rotatingP a s^2+rotatingQ a s^2)*(Real.sin_sq_add_cos_sq (rotatingAngle a s))
  change rotatingX a s^2+rotatingY a s^2=_
  rw [cart]
  change rotatingTrajectory (seed (parameters L)) s 2^2+rotatingTrajectory (seed (parameters L)) s 3^2=_
  rw [trajectory]
  change (-5/18*k s^3)^2+(5/6*k s*v s)^2=_
  linear_combination (25/36)*(k s)^2*(energy s)

theorem sup_radius (L : ℝ) :
    (∀s,rotatingX (seed (parameters L)) s^2+rotatingY (seed (parameters L)) s^2≤d^2) ∧
      (rotatingX (seed (parameters L)) 0)^2+(rotatingY (seed (parameters L)) 0)^2=d^2 := by
  constructor
  · intro s
    rw [radius_sq]
    by_contra! h
    have pos:=d_pos
    have q : (d^2)^2 < (5/6*k s^2)^2 := by gcongr
    nlinarith only [q,d_pow,energy s,sq_nonneg (v s)]
  · rw [radius_sq]
    have a : k 0=3/d := by simp [k,phaseAngle,clock,BernoulliGeometry.curvature,BernoulliGeometry.height,BernoulliGeometry.root]
    rw [a];field_simp [d_pos.ne'];nlinarith only [d_pow]

#print axioms radius_sq
#print axioms sup_radius
end ClosedSimilarity.AxisReturn.ZeroAngle.Bernoulli
