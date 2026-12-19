import SolitonClassification.Limits.FieldCosts

/-! # First-order transport on a moment and its phase derivative -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Exponential
open Branch

namespace Frame
variable (d : Frame)

structure Parts where
  weight : Test
  angle : Test
  X : Test
  H : Test
  Y : Test

def drift : Parts := ⟨d.W, d.phase, d.dx, d.dE, d.dy⟩
def spin : Parts := ⟨0, 0, V₀, (2:ℝ) • d.Z, U⟩

structure Controlled (P : Parts) : Prop where
  w : d.Cost P.weight 2 64
  z : d.Cost P.angle 2 64
  x : d.Cost P.X 2 64
  e : d.Cost P.H 2 64
  y : d.Cost P.Y 2 64

theorem controlled_drift : d.Controlled d.drift :=
  ⟨d.cost_W.mono (by decide) (by norm_num), d.cost_angle.mono (by decide) (by norm_num),
    d.cost_dx,d.cost_dE,d.cost_dy⟩

theorem controlled_spin : d.Controlled d.spin :=
  ⟨d.cost_zero.mono (by decide) (by norm_num),d.cost_zero.mono (by decide) (by norm_num),
    d.cost_V.mono (by decide) (by norm_num),(d.cost_Z.smul _).mono (by decide) (by norm_num),
    d.cost_U.mono (by decide) (by norm_num)⟩

def act (P : Parts) (n i j k : ℕ) (f g : Wave) : Test :=
  ((n:ℝ)-1) • (P.weight*d.atom i j k f) + P.angle*d.atom i j k g +
  (i:ℝ) • (P.X*d.atom (i-1) j k f) + (j:ℝ) • (P.H*d.atom i (j-1) k f) +
  (k:ℝ) • (P.Y*d.atom i j (k-1) f)

theorem Dom.weaken {d : Frame} {T : Reading} {N n : ℕ} {A B : ℝ}
    (h : d.Dom T N A) (s : n≤N) (m : A≤B) : d.Dom T n B := by
  intro i j k p l f
  exact (h i j k p (l.trans s) f).trans (mul_le_mul_of_nonneg_right m (norm_nonneg f))

end Frame

end Exponential

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Exponential.Frame.controlled_drift
#print axioms ClosedSimilarity.Limits.Exponential.Frame.controlled_spin
