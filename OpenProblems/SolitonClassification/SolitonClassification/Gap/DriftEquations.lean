import SolitonClassification.Gap.ScaledRemainders

/-! # Exact angular equations in terms of mass and impulse -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
open Branch
namespace Selected
open SlowStress
namespace Gap

namespace Directed
variable {s : Support} (d : Directed s)
include d


theorem drift_eqX (t : ℝ) :
    s.ν*s.vx t/s.Y t=
      driftX (s.mass t/(s.impulse t/s.ν)) (s.aY t) + s.ν*((s.p.a-1)*γ)/s.Y t+
        s.ν*(s.vx t-meanX s.p.a (s.X t) (s.Y t))/s.Y t := by
  have h := d.wp t
  have k := d.y_ne t
  have l := s.νp
  unfold Support.mass Support.sumSq Support.impulse Support.aY driftX meanX
  field_simp
  ring

theorem drift_eqY (t : ℝ) :
    s.ν*s.vy t/s.Y t=
      driftY (s.aX t)+s.ν*(s.p.b*γ)/s.Y t+
        s.ν*(s.vy t-meanY s.p.b (s.X t) (s.Y t))/s.Y t := by
  have h := d.y_ne t
  unfold Support.aX driftY meanY
  field_simp
  ring

end Directed

namespace Aligned
variable {s : ℕ → Support} {k : ℝ} (a : Aligned s k)
include a

theorem quotient_mass (t : ℕ → ℝ) :
    Tendsto (fun n => (s n).mass (t n)/((s n).impulse (t n)/(s n).ν)) atTop (𝓝 k) := by
  have h := (a.mass t).div (a.value t) a.nonzero
  rw [←a.square,sq, mul_div_cancel_right₀ _ a.nonzero] at h
  exact h

end Aligned

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Directed.drift_eqX
#print axioms ClosedSimilarity.Limits.Selected.Gap.Directed.drift_eqY
#print axioms ClosedSimilarity.Limits.Selected.Gap.Aligned.quotient_mass
