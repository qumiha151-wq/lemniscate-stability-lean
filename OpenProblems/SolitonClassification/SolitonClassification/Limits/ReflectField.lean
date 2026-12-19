import SolitonClassification.Limits.ReflectWave
import SolitonClassification.Limits.FixedInputs

/-! # Time reversal of the exact phase dynamics reverses the rotation coefficient -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Phased

def flip (z : State) : State := (-X z,Y z,W z,A z,-B z)
def mirror (f : ℝ → State) (t : ℝ) := flip (f (-t))

theorem flip_d {f : ℝ → State} {d : State} {t : ℝ} (h : HasDerivAt f d t) :
    HasDerivAt (flip ∘ f) (flip d) t :=
  (left_d h).neg.prodMk ((left_d (right_d h)).prodMk
    ((left_d (right_d (right_d h))).prodMk
    ((left_d (right_d (right_d (right_d h)))).prodMk
    (right_d (right_d (right_d (right_d h)))).neg)))

theorem flip_speed (ε m v : ℝ) (z : State) :
    speed ε m v (flip z)=speed ε m (-v) z := by
  simp [speed,flip,X,Y,W,load]

theorem flip_field (ε m v : ℝ) (z : State) :
    -flip (field ε m (-v) z)=field ε m v (flip z) := by
  rw [field,field,flip_speed]
  simp only [flip,X,Y,W,A,B,triple,raw,load,Prod.smul_mk,smul_eq_mul,Prod.neg_mk]
  ext <;> ring

theorem Trajectory.reverse {r : ℝ} {f : ℝ → State} (a : Trajectory r f) :
    Trajectory r (mirror f) := by
  refine ⟨a.positive,fun _ => a.live _,fun t => ?_,fun t => ?_⟩
  · have k := a.forward (-t)
    rw [(wave_reverse r t).1,(wave_reverse r t).2] at k
    rwa [mirror,flip_speed]
  apply ((flip_d (a.derivative (-t))).scomp t (hasDerivAt_id' t).neg).congr_deriv
  rw [neg_one_smul,waveField,waveField,mirror,(wave_reverse r t).1,(wave_reverse r t).2,flip_field]

end Phased

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Phased.Trajectory.reverse
